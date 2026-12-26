"""Read Rattle's P1 source subset directly. This is an independent finite cross-check."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import json
import operator
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
ref = SimpleNamespace(**runpy.run_path(str(HERE/'verify.py')))
require = ref.require
TX = {'-':0, 'r':1, 'w':2}
SERIES = ('A','B','A2')
EVENTS = set(ref.NEXT) | {'other'}
SIG = {name:'s:Owner' for name in EVENTS}
SIG.update({name:'s:Owner,phase:u8' for name in (ref.STAGE, ref.REFUSE, ref.DENY, ref.REPLAY)})
SIG['deliver_credit'] = 's:Owner,in_flight:u8'
SIG['initial'] = ''
J_SPEC = ('from Prim.Native.Nat use ℕ from native.Bool use eqb from std.Bool use cond '
          'abbrev pub j : ℕ → ℕ j t = cond (eqb t 2) 1 0')


def normal(text):
    return ' '.join(text.split())


def integer(x,width):
    require(type(x) is int and 0 <= x < (1 << width), 'unsigned range')
    return x


def owner(xs):
    return tuple(integer(x,w) for x,w in zip(xs,(8,16,8,8),strict=True))


def represent(point):
    c,n,j,b,t = point
    require(j == int(t=='w'), 'J')
    return owner((n,b,TX[t],c))


# Small allowlist grammar. Unsupported syntax is never passed to eval or a shell.
def number(src):
    src = src.strip()
    for op,fn in (('+',operator.add),('*',operator.mul)):
        if op in src:
            left,right = map(number,src.split(op,1))
            return lambda env: fn(left(env),right(env))
    if re.fullmatch(r'[0-9]+',src):
        k = int(src)
        return lambda env:k
    if src in ('phase','in_flight'):
        return lambda env:env[src]
    if re.fullmatch(r'(s|result)\.[0-3]',src):
        key,i = src.split('.')
        return lambda env:env[key][int(i)]
    if src.startswith('specs.j '):
        arg = number(src[len('specs.j '):])
        return lambda env:int(arg(env)==2)
    raise ValueError('unsupported term ' + src)


def relation(src):
    if src.startswith('¬ (') and src.endswith(')'):
        inner = relation(src[3:-1].strip())
        return lambda env:not inner(env)
    f = re.fullmatch('([^≡≤<]+)([≡≤<])([^≡≤<]+)',src)
    require(f, 'unsupported clause ' + src)
    left, right = number(f[1]), number(f[3])
    op = {'≡':operator.eq, '≤':operator.le, '<':operator.lt}[f[2]]
    return lambda env:op(left(env),right(env))


def body(src):
    if src == 's':
        return lambda env:env['s']
    require(src.startswith('(') and src.endswith(')'), 'unsupported body')
    fields = list(map(number,src[1:-1].split(',')))
    require(len(fields) == 4, 'owner size')
    return lambda env:owner([f(env) for f in fields])


def parse(raw,spec):
    require(normal(spec.decode()) == J_SPEC, 'unexpected j definition')
    source = normal(re.sub(r'//[^\n]*','',raw.decode()))
    header = '#![targets("x86_64-linux")] pub type Owner = (u8, u16, u8, u8);'
    require(source.startswith(header), 'Owner header')
    rest, funcs = source[len(header):].strip(), {}
    while rest:
        sign = re.match(r'#\[total\] pub fn ([a-z_]+)\(([^()]*)\) -> Owner ',rest)
        require(sign and sign[1] in SIG and sign[1] not in funcs, 'unknown or repeated function')
        name = sign[1]
        require(sign[2].replace(' ','') == SIG[name], 'arguments ' + name)
        rest = rest[sign.end():]
        contracts = {'requires':{}, 'ensures':{}}
        while clause := re.match(r'(requires|ensures) ([a-z_]+) \{ ([^{}]+) \} ',rest):
            target = contracts[clause[1]]
            require(clause[2] not in target, 'repeated clause')
            target[clause[2]] = relation(clause[3])
            rest = rest[clause.end():]
        match = re.match(r'\{ ([^{}]+) \}',rest)
        require(match, 'body ' + name)
        funcs[name] = (contracts['requires'], contracts['ensures'],body(match[1]))
        rest = rest[match.end():].strip()
    require(funcs.keys() == SIG.keys(), 'function coverage')
    return funcs


def failing(predicates,env):
    return [name for name,fn in predicates.items() if not fn(env)]


def run(function,env):
    pre,post,compute = function
    require(not failing(pre,env), 'disabled step')
    result = compute(env)
    return result,failing(post,dict(env,result=result))


def replay_destinations(funcs):
    # Hold effects, funds, clock fixed at their required values on this reached input.
    pre,post,_ = funcs[ref.REPLAY]
    env = {'s':owner((1,410,1,1)), 'phase':0}
    require(not failing(pre,env), 'replay witness must be enabled')
    rejected = Counter()
    accepted = []
    for tx in range(256):
        errors = failing(post,dict(env,result=owner((1,410,tx,1))))
        if errors:
            rejected[','.join(errors)] += 1
        else:
            accepted.append(tx)
        code = [] if tx==0 else ['consumed' if tx==1 else 'capacity' if tx==2 else 'range']
        require(errors == code, 'replay output contract')
    return dict(pre=env['s'], phase=env['phase'], fixed_N_B_C=[1,410,1],
                allowed_tx=accepted,rejected_by_clause=rejected)


def compare(funcs,graphs):
    matrix = Counter()
    profiles = {}
    for profile,(root,table,C) in graphs.items():
        def project(s):
            return represent(ref.point(s,C[s]))
        require(run(funcs['initial'],{}) == (project(root),[]), 'initial')
        violations = Counter()
        bad_calls, total = 0,0
        for s,arcs in table.items():
            env = dict(s=project(s),phase=integer(s.phase,8),in_flight=integer(s.in_flight,8))
            possible = {k for k in EVENTS if not failing(funcs[k][0],env)}
            expected = {event if event in ref.NEXT else 'other' for event in arcs}
            require(possible == expected, 'precondition coverage')
            for event,t in arcs.items():
                name = event if event in ref.NEXT else 'other'
                out,failed = run(funcs[name],env)
                y = project(t)
                matrix[(env['s'],name,y,out)] += 1
                total += 1
                if out != y:
                    bad_calls += 1
                violations.update(failed)
        profiles[profile] = dict(inputs=len(table), calls=total, output_mismatches=bad_calls,
                                 failed_ensures=dict(violations))
    return profiles,matrix


def report(root):
    finite = ref.report()
    require(ref.encode(finite) == (HERE/'results.json').read_bytes(), 'R1 evidence')
    g,_,_ = ref.inputs()
    graphs = {}
    for name in ref.PROFILES:
        start = g['World']()
        table = ref.relation(g,name,start)
        graphs[name] = (start,table,ref.potential(start,table))

    expected = {}
    for row in finite['projection']:
        key = (represent(row['pre']),row['event'].lower(),represent(row['post']))
        require(key not in expected, 'overlapping classes')
        expected[key] = sum(row['counts'])

    sources = {name:(root/name/'target/src/lib.rt').read_bytes() for name in SERIES}
    specs = {name:(root/name/'target/specs/Lib.antt').read_bytes() for name in SERIES}
    require(len(set(specs.values())) == 1 and sources['A']==sources['A2'], 'restoration')
    diffs = [(i,a,b) for i,(a,b) in enumerate(zip(sources['A'],sources['B'],strict=True)) if a!=b]
    require(len(diffs)==1 and diffs[0][1:]==(48,50), 'control byte')

    results, predictions = {}, {}
    for name in SERIES:
        functions = parse(sources[name],specs[name])
        summary, matrix = compare(functions,graphs)
        require(len(matrix)==14, 'number of classes')
        for (x,event,y,out),weight in matrix.items():
            require(weight == expected[(x,event,y)], 'projection counts')
            want = (1,410,2,1) if name=='B' and event==ref.REPLAY else y
            require(out == want, 'step discrepancy ' + event)
            predictions.setdefault((x,event,y),{})[name] = out
        for profile,counts in summary.items():
            replays = sum(finite['profiles'][profile]['phases'][ref.REPLAY]) if name=='B' else 0
            require(counts['output_mismatches']==replays, 'output count')
            require(counts['failed_ensures']==({'capacity':replays} if replays else {}), 'postcondition failures')
        results[name] = dict(profiles=summary,source_sha256=sha256(sources[name]).hexdigest(),
                             replay_destinations=replay_destinations(functions))
    projections = [dict(pre=x,call=event,post=y,outputs=predictions[x,event,y],count=n)
                   for (x,event,y),n in sorted(expected.items())]
    return dict(scope='finite evaluation of parsed target source, not compiler execution',
                owner_columns=['N','B','tx','C'],tx=TX,variants=results,
                target_specs_sha256=sha256(specs['A']).hexdigest(), mutation_offset=diffs[0][0],
                classes=projections)


if __name__ == '__main__':
    require(sys.argv[1:] in ([],['--report']), 'usage bridge.py [--report]')
    result = report(HERE.parent/'series')
    data = ref.encode(result)
    if sys.argv[1:]:
        sys.stdout.buffer.write(data)
    else:
        require(data == (HERE/'bridge.json').read_bytes(), 'stored bridge mismatch')
        print(json.dumps(dict(status='R1_P1_SOURCE_MATCH',classes=len(result['classes']),
                  mismatches={k:sum(p['output_mismatches'] for p in v['profiles'].values())
                              for k,v in result['variants'].items()}),sort_keys=True))
