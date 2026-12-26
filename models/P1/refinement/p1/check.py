"""P1 design test, Python only. No Green, Rattle, or AnTT execution."""
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import json, runpy

HERE = Path(__file__).resolve().parent

def require(ok, why):
    if not ok:
        raise ValueError(why)

def pinned(path, digest):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == digest, 'pin '+path.name)
    return raw

plan = json.loads(pinned(HERE/'plan.json','c8f239b2cc593db45db9619ffc640814fe1e7d8d3208bae4d488ddd9802c7bef'))
source = HERE.parent/'reference/graph.py'
pinned(source,plan['graph_sha256'])
g = runpy.run_path(str(source))
init = tuple(plan['initial_owner'])
credit = plan['credit']
stage,commit,replay = 'bank_approves_and_stages','bank_commit','same_body_replay'
focus = {'deliver_credit',stage,commit,replay,'rollback','bank_refuses','validation_denied'}

def owner(s):
    return s.posts,s.posted,s.tx

# Abstract guards omit transport/clock choices. The projection permits more edges.
# No bound on the output or on the number of posts is used to generate successors.
def candidates(x):
    n,b,t = x
    if t == '-':
        yield 'deliver_credit',(n,b,'r')
    if t == 'r':
        yield 'validation_denied',(n,b,'-')
        if n == 0:
            yield 'bank_refuses',(n,b,'-')
            yield stage,(n,b,'w')
        else:
            yield replay,(n,b,'-')
    if t == 'w':
        yield 'rollback',(n,b,'-')
        yield commit,(n+1,b+credit,'-')

def invariant(owner_state):
    n,b,t = owner_state
    return (type(n) is type(b) is int and t in ('-','r','w')
            and 0 <= n and n+int(t=='w') <= 1 and b == 276+134*n)

def verify_init(x):
    require(x==init and invariant(x),'INIT')

def closure():
    work=deque([init])
    states={init}
    edges=[]
    while work:
        x=work.popleft()
        for label,y in candidates(x):
            edges.append((x,label,y))
            if y not in states:
                states.add(y)
                work.append(y)
    require(sorted(states)==[tuple(r) for r in plan['core_shape']], 'abstract support')
    require(all(invariant(x) for x in states), 'preservation')
    return sorted(edges)

def expected_actions(s):
    labels = set()
    if s.tx=='-' and s.in_flight>0:
        labels.add('deliver_credit')
    if s.tx=='r':
        if s.phase>0:
            labels.add('validation_denied')
        elif s.posts==0:
            labels.update(('bank_refuses',stage))
        else:
            labels.add(replay)
    if s.tx=='w':
        labels.update(('rollback',commit))
    return labels

def coverage(s,labels):
    require(expected_actions(s)==set(labels)&focus,'COVERAGE')

def edge(x,label,y):
    possible = dict(candidates(x))
    if label in focus:
        require(label in possible,'GUARD')
    n,b,t = x
    require(y[0] == n + int(label==commit),'DELTA_COUNT')
    require(y[1] == b + (134 if label==commit else 0),'DELTA_BALANCE')
    require(y[2] == possible.get(label,x)[2],'PHASE')
    require(invariant(y),'INVARIANT')

def explore(profile,abstract):
    p=g['Policy'](duplicate_q=profile=='duplicate',ordinal=profile=='ordinal')
    root=g['World']()
    verify_init(owner(root))
    todo=deque([root])
    seen={root}
    table={}
    counts=Counter()
    realized=set()
    while todo:
        s=todo.popleft()
        rows=list(g['enabled'](s,p))  # intentionally independent of g.check and g.walk
        labels=table[s]=dict(rows)
        require(len(labels)==len(rows),'ambiguous label')
        coverage(s,labels)
        for a,t in rows:
            edge(owner(s),a,owner(t))
            counts[a]+=1
            if a in focus:
                realized.add((owner(s),a,owner(t)))
            if t not in seen:
                todo.append(t)
                seen.add(t)
    require(realized==set(abstract),'abstract edges')
    require([len(table),sum(counts.values())]==plan['sizes'][profile],'R1 sizes')
    traces={}
    for name,path in plan['witnesses'].items():
        s=root
        rows=[owner(s)]
        for a in path:
            s=table[s][a]
            rows.append(owner(s))
        require(rows[-1]==(init if name=='rollback' else (1,410,'-')),'witness '+name)
        traces[name]=rows
    return dict(inputs=len(table),edges=sum(counts.values()),labels=counts,
                commits_after_phase0=sum(commit in es and w.phase>0 for w,es in table.items()),
                traces=traces),table

def controls(table):
    # Mutations target actual reached inputs. Each test rechecks its original.
    tested={}
    def test(k,bad,restore):
        restore()
        try:
            bad()
        except ValueError as e:
            require(str(e)==plan['controls'][k],k)
            tested[k]=str(e)
        else:
            raise ValueError('unexpected pass '+k)
        restore()
    test('prepopulated',lambda:verify_init((1,410,'-')),lambda:verify_init(init))
    def before(name):
        s=g['World']()
        for a in plan['witnesses'][name][:-1]:
            s=table[s][a]
        return s
    s=before('commit')
    test('dropped_commit',lambda:coverage(s,set(table[s])-{commit}),lambda:coverage(s,table[s]))
    for k,w,label,y in [
        ('second_stage','replay',stage,(1,410,'w')),
        ('commit_noop','commit',commit,(0,276,'-')),
        ('double_commit','commit',commit,(2,544,'-')),
        ('wrong_amount','commit',commit,(1,409,'-')),
        ('live_reservation_after_commit','commit',commit,(1,410,'w')),
        ('rollback_credits','rollback','rollback',(1,410,'-')),
        ('replay_credits','replay',replay,(2,544,'-')),
        ('erase_prior_credit','replay',replay,(0,276,'-'))]:
        s=before(w)
        a=plan['witnesses'][w][-1]
        test(k,lambda:edge(owner(s),label,y),
             lambda:edge(owner(s),a,owner(table[s][a])))
    require(tested==plan['controls'],'coverage of controls')
    return tested

def alias_probe():
    # Separate thought experiment. Two distinct IDs are not an input to World.
    requests=[('ledger-1','debit-7','op-11'),('ledger-1','debit-7','op-12')]
    def count(key):
        seen=set()
        commits=0
        for r in requests:
            if key(r) not in seen:
                seen.add(key(r))
                commits+=1
        return commits
    result=dict(same_debit_new_id=count(lambda r:r[:2]),operation_id_only=count(lambda r:r[2]))
    require(result==plan['alias_probe'],'alias')
    return result

def report():
    ab=closure()
    rows={}
    for name in ('single','duplicate','ordinal'):
        rows[name],w=explore(name,ab)
        rows[name]['controls']=controls(w)
    return dict(P1='OPEN',native='NOT_RUN',scope='Python owner projection and R1 edges only',
                abstract_edges=ab,profiles=rows,separate_alias_toy=alias_probe())

if __name__=='__main__':
    r=report()
    data=(json.dumps(r,indent=2,sort_keys=True)+'\n').encode()
    require(data==(HERE/'results.json').read_bytes(),'offline replay')
    counts=list(r['profiles'].values())
    print(json.dumps(dict(P1='OPEN',native='NOT_RUN',owner_edges=len(r['abstract_edges']),
             R1_edges=sum(c['edges'] for c in counts),commits=sum(c['labels'][commit] for c in counts),
             controls_per_profile=len(plan['controls'])),sort_keys=True))
