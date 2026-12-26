"""R1/P1 finite correspondence, including an event-only potential. Stdlib Python 3.11+."""
from collections import Counter, deque
from dataclasses import astuple, replace
from hashlib import sha256
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    'p1/README.md': 'c2e2c12e5a204a1ea2869141aa6138ec08007697820a5fc45a249c3b2585cd6b',
    'p1/check.py':     'e143a487f868326f43e64729a1a99d983a581bc02bc38e3dad0728c657fe16a1',
    'p1/plan.json':    'c8f239b2cc593db45db9619ffc640814fe1e7d8d3208bae4d488ddd9802c7bef',
    'p1/results.json': '2cee87c9173986c81cd6ce43e476db1f06445fadd4a086a0958bd659333613a3',
    'reference/graph.py': '8ec24027f4378ded10eeb27d0f48c03e53e2f55503882fb26396734d7ab43037',
}
PROFILES = ('single', 'duplicate', 'ordinal')
STAGE, COMMIT, REPLAY = 'bank_approves_and_stages', 'bank_commit', 'same_body_replay'
RECEIVE, DENY, REFUSE, DROP = 'deliver_credit', 'validation_denied', 'bank_refuses', 'rollback'
NEXT = {RECEIVE:'r', DENY:'-', REFUSE:'-', STAGE:'w', COMMIT:'-', DROP:'-', REPLAY:'-'}


def require(ok, code):
    if not ok:
        raise ValueError(code)


def encode(obj):
    return (json.dumps(obj, sort_keys=True, indent=2) + '\n').encode('ascii')


def inputs():
    for name, digest in PINS.items():
        require(sha256((HERE/name).read_bytes()).hexdigest() == digest, 'pin ' + name)
    old = runpy.run_path(str(HERE/'p1/check.py'))['report']()
    require(encode(old) == (HERE/'p1/results.json').read_bytes(), 'old P1 replay')
    return runpy.run_path(str(HERE/'reference/graph.py')), json.loads((HERE/'p1/plan.json').read_bytes()), old


def relation(g, profile, start):
    # Use only the original transition generator. No walk/check or P1 filter.
    policy = g['Policy'](duplicate_q=profile == 'duplicate', ordinal=profile == 'ordinal')
    table = {}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        if s in table:
            continue
        arcs = list(g['enabled'](s, policy))
        table[s] = dict(arcs)
        require(len(arcs) == len(table[s]), 'ambiguous label')
        todo.extend(table[s].values())
    return table


def potential(start, table):
    # Treat nodes as opaque IDs. C is propagated from the event label alone.
    C = {start: 0}
    pending = deque([start])
    while pending:
        node = pending.popleft()
        for label, target in table[node].items():
            n = C[node] + int(label == COMMIT)
            if target in C:
                require(C[target] == n, 'path_conflict')
            else:
                C[target] = n
                pending.append(target)
    require(C.keys() == table.keys(), 'unreachable input')
    return C


def point(s, c):
    return (c, s.posts, int(s.tx == 'w'), s.posted, s.tx)


def violations(s, c):
    C, N, J, B, tx = point(s, c)
    require(all(type(i) is int for i in (C,N,B)) and tx in ('-','r','w'), 'type')
    clauses = {'N_eq_C':N == C, 'nonnegative':N >= 0, 'capacity':N + J <= 1, 'balance':B == 276 + 134*N}
    return [k for k,v in clauses.items() if not v]


def coverage(s, labels):
    expected = set()
    if s.tx == '-' and s.in_flight > 0:
        expected = {RECEIVE}
    elif s.tx == 'r':
        expected = {DENY} if s.phase > 0 else ({STAGE,REFUSE} if s.posts == 0 else {REPLAY})
    elif s.tx == 'w':
        expected = {COMMIT,DROP}
    require(set(labels).intersection(NEXT) == expected, 'coverage')


def step(s, c, label, t, d):
    require(not violations(s, c), 'precondition')
    require(d == c + int(label == COMMIT), 'delta_C')
    failures = violations(t, d)
    require(not failures, ','.join(failures))
    require(t.tx == NEXT.get(label,s.tx), 'tx')
    require(t.posts == s.posts + int(label == COMMIT), 'delta_N')
    require(t.posted == s.posted + 134 * int(label == COMMIT), 'delta_B')


def trace(start, table, C, labels):
    path = [start]
    for a in labels:
        path.append(table[path[-1]][a])
    rows = [[label, *point(s, C[s]), s.phase, s.in_flight, s.out]
            for label, s in zip(['INIT'] + labels, path, strict=True)]
    return path, rows


def controls(start, table, C, paths):
    tested = Counter()

    def reject(name, code, original, mutant):
        original()
        try:
            mutant()
        except ValueError as err:
            require(str(err) == code, name + ' unexpected rejection ' + str(err))
        else:
            raise ValueError('mutation accepted ' + name)
        original()
        tested[name] += 1

    # Label a genuine self-loop as a commit. The join alone must expose it.
    changed = dict(table[start])
    changed[COMMIT] = changed.pop('inspect')
    reject('commit_self_loop', 'path_conflict', lambda:potential(start,table),
           lambda:potential(start,{**table,start:changed}))

    for s, arcs in table.items():
        for a,t in arcs.items():
            def test(name, code, target, d):
                reject(name, code, lambda:step(s,C[s],a,t,C[t]),
                       lambda:step(s,C[s],a,target,d))
            if a == REPLAY:
                # Only the capacity clause fails among the four invariant clauses.
                test('replay_opens_w', 'capacity', replace(t,tx='w'), C[t])
                test('replay_erases_post', 'N_eq_C', replace(t,posts=0,posted=276), C[t])
            if a == COMMIT:
                test('unobserved_commit', 'delta_C', t, C[t]-1)
                test('short_credit', 'balance', replace(t,posted=409), C[t])
                if s.phase > 0:
                    reject('late_commit_omitted', 'coverage', lambda:coverage(s,arcs),
                           lambda:coverage(s,set(arcs)-{a}))
            if a == DENY and s.posts == 0:
                reject('late_approval_added', 'coverage', lambda:coverage(s,arcs),
                       lambda:coverage(s,set(arcs)|{STAGE}))
            if a == 'pickup' and s.tx == 'w':
                test('pickup_discards_w', 'tx', replace(t,tx='-'), C[t])
            if a in ('release_commit','save_commit'):
                test('count_' + a, 'delta_C', t, C[t]+1)

    before = paths['retry_after_rollback'][-3]
    reject('deny_first_approval_after_rollback', 'coverage', lambda:coverage(before,table[before]),
           lambda:coverage(before,set(table[before])-{STAGE}))
    require(len(tested) == 11, 'unexercised control')
    return tested


def explore(g, plan, profile, prior):
    start = g['World']()
    table = relation(g, profile, start)
    C = potential(start, table)
    require(point(start, C[start]) == (0,0,0,276,'-'), 'base')
    edges = set()
    rows = Counter()
    for s, arcs in table.items():
        coverage(s, arcs)
        for a,t in arcs.items():
            step(s, C[s], a, t, C[t])
            edges.add((s,a,t))
            rows[(point(s, C[s]), a if a in NEXT else 'OTHER', point(t,C[t]))] += 1
    require([len(table),len(edges)] == plan['sizes'][profile], 'profile size')
    require(Counter(a for s,a,t in edges) == prior['labels'], 'label counts')

    witnesses = dict(plan['witnesses'])
    witnesses['commit_phase1'] = [a for a in witnesses['late_commit'] if a != 'deadline']
    paths, traces = {}, {}
    for key, labels in witnesses.items():
        paths[key], traces[key] = trace(start, table, C, labels)
        target = paths[key][-1]
        end = (0,0,0,276,'-') if key == 'rollback' else (1,1,0,410,'-')
        require(point(target,C[target]) == end, 'witness ' + key)
    for key in ('replay','retry_after_rollback'):
        pt = paths[key]
        require([s.in_flight for s in pt[:7]] == [0,0,2,1,1,1,0], 'packet copies')
        require(all(s.out == 1 for s in pt[2:]), 'single transmission')
    require([C[s] for s in paths['retry_after_rollback']] == [0]*8+[1], 'first post after rollback')
    s,t = paths['replay'][-2:]
    require(point(s,C[s]) == (1,1,0,410,'r') and s.phase == 0, 'replay input')
    require(paths['commit_phase1'][-1].phase == 1 and paths['late_commit'][-1].phase == 2, 'late phase')
    witness_bad = replace(t,tx='w')
    failures = violations(witness_bad,C[t])
    require(failures == ['capacity'], 'mutation specificity')
    example = dict(input=point(s,C[s]), event=REPLAY, good=point(t,C[t]),
                   bad=point(witness_bad,C[t]), failed_invariant_clauses=failures)
    tests = controls(start, table, C, paths)
    counts = dict(inputs=len(table), edges=len(edges), max_C=max(C.values()), self_loops=sum(s==t for s,a,t in edges),
                  edges_to_known_state=len(edges)-len(table)+1, tests=tests,
                  phases={label:hist(edges,label) for label in (STAGE,COMMIT,DROP,REPLAY)})
    return counts, edges, rows, traces, example


def hist(edges,label):
    return [sum(a == label and s.phase == i for s,a,t in edges) for i in (0,1,2)]


def report():
    g, plan, old = inputs()
    states, distinct, all_edges, cases = set(), set(), [], {}
    profiles, rows = {}, {}
    tests = Counter()
    for name in PROFILES:
        summary, edges, freq, traces, example = explore(g, plan, name, old['profiles'][name])
        states.update(s for s,a,t in edges)
        distinct.update(edges)
        all_edges.extend(edges)
        tests.update(summary['tests'])
        profiles[name],rows[name] = summary,freq
        cases[name] = (traces,example)
    require(cases['single'] == cases['duplicate'] == cases['ordinal'], 'witness discrepancy')
    traces, example = cases['single']
    require(rows['single'].keys() == rows['duplicate'].keys() == rows['ordinal'].keys(), 'abstract support')
    matrix = [dict(pre=x,event=a,post=y,counts=[rows[k][(x,a,y)] for k in PROFILES])
              for x,a,y in sorted(rows['single'])]
    support = {x for x,a,y in rows['single']}
    require(len(support) == 5 and len(matrix) == 14 and sum(r['event']=='OTHER' for r in matrix)==5, 'matrix')
    expect = dict(inputs=1073, distinct_inputs=463, edges=7926, distinct_edges=3616,
                  commits=152, distinct_commits=64, phase=[48,48,56], late_commits=104, other=6972, replays=47)
    actual = dict(inputs=sum(p['inputs'] for p in profiles.values()), distinct_inputs=len(states),
                  edges=len(all_edges), distinct_edges=len(distinct), commits=sum(hist(all_edges,COMMIT)),
                  distinct_commits=sum(hist(distinct,COMMIT)), phase=hist(all_edges,COMMIT),
                  late_commits=sum(hist(all_edges,COMMIT)[1:]), other=sum(a not in NEXT for s,a,t in all_edges),
                  replays=sum(hist(all_edges,REPLAY)))
    require(actual == expect, 'aggregate mismatch')
    require(tests['replay_opens_w'] == 47 and tests['late_commit_omitted'] == 104, 'mutation counts')
    return dict(scope='R1 finite event projection only', source_sha256=PINS, old_design_replay='byte-exact',
                old_control_runs=3*len(plan['controls']), totals=actual, profiles=profiles, profile_order=PROFILES,
                new_controls=tests, new_rejections=sum(tests.values()), original_rechecks=sum(tests.values()),
                point_columns=['C','N','J','B','tx'], projection=matrix, replay_control=example,
                trace_columns=['event','C','N','J','B','tx','phase','in_flight','out'], traces=traces)


if __name__ == '__main__':
    require(sys.argv[1:] in ([],['--report']), 'usage verify.py [--report]')
    result = report()
    data = encode(result)
    if sys.argv[1:]:
        sys.stdout.buffer.write(data)
    else:
        require(data == (HERE/'results.json').read_bytes(), 'stored report mismatch')
        print(json.dumps(dict(status='R1_P1_FINITE_MATCH', **result['totals'],
                              new_rejections=result['new_rejections'], old_control_runs=result['old_control_runs']),
                         sort_keys=True))
