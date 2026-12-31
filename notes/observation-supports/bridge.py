"""An independent finite check of the three-bit bridge. Pass a reviewed
local copy of Radik math3_join.py to compare with the published M2 functions.
No runtime, credentials or external dependencies are required.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__: raise RuntimeError("Enable assertions")
if len(sys.argv)>2: raise SystemExit('At most one argument')
impl=None
if len(sys.argv)==2:
    source=Path(sys.argv[1]).read_bytes()
    if sha256(source).hexdigest()!='156b4c08e90bc9403a10c5e56de4dcf40606b58ba239c651f67b4fff3a5ea557':
        raise SystemExit("Expected the published M2 source at 82158b1")
    impl={'__name__':'pinned_join'}
    exec(compile(source,'math3_join.py','exec'),impl)
cells=tuple(product((0,1),repeat=3))
square=tuple(product((0,1),repeat=2))
pairs=((0,1),(1,2),(0,2))
schemas=("AB","BC","AC")
def project(support):
    return tuple(frozenset((x[i],x[j]) for x in support) for i,j in pairs)
def sets():
    labels=Counter()
    projs=Counter(project([v for i,v in enumerate(cells) if mask>>i&1]) for mask in range(1,256))
    options=[frozenset(v for i,v in enumerate(square) if mask>>i&1) for mask in range(1,16)]
    for p in product(options,repeat=3):
        views={}
        agree=True
        for fields,rows in zip(schemas,p):
            for j,k in enumerate(fields):
                axis={v[j] for v in rows}
                if views.setdefault(k,axis)!=axis: agree=False
        join=[v for v in cells if all((v[i],v[j]) in s for s,(i,j) in zip(p,pairs))]
        if impl:
            out=impl["set_report"](schemas,p)
            assert out['status']=='checked'
            assert (out['pairwise'],out['size'],out['coverage'],out['unique'])==(agree,len(join),bool(projs[p]),projs[p]==1)
        if agree:
            case='empty' if not join else 'loss' if not projs[p] else 'unique' if projs[p]==1 else 'multiple'
            labels[case]+=1
    print("nonempty pair relations",len(options)**3,"agree",sum(labels.values()),dict(labels))
    print("exact support sets with three full projections",projs[(frozenset(square),)*3])
    print("total exact realizations",sum(projs.values()))
    assert labels=={'empty':4,'loss':236,'unique':120,'multiple':45}
    assert sum(projs.values())==255
    assert projs[(frozenset(square),)*3]==35
    # Every inconsistent parity triangle yields a different missing pair
    # when preferred pair outcomes have count 4 and the others count 2.
    observed=set()
    for pref in product((0,1),repeat=3):
        if sum(pref)%2==0: continue
        sets=[frozenset((u,v) for u,v in square if (u^v)==p) for p in pref]
        assert not any(all((v[i],v[j]) in s for s,(i,j) in zip(sets,pairs)) for v in cells)
        weights=tuple(2*int(sum((v[i]^v[j])==p for (i,j),p in zip(pairs,pref))==2) for v in cells)
        desired=tuple(4 if (u^v)==p else 2 for p in pref for u,v in square)
        assert margins(weights)==desired
        holes=tuple(i for i,w in enumerate(weights) if not w)
        observed.add(holes)
        if impl:
            assert impl['set_report'](schemas,sets)['size']==0
            result=impl['bag_report'](schemas,[dict(zip(square,desired[k:k+4])) for k in (0,4,8)])
            assert result['unique'] and result['solutions']==1
        print('inequality pattern AB BC AC',pref,'missing',' '.join(format(i,'03b') for i in holes))
    assert observed=={(0,7),(1,6),(2,5),(3,4)}
def compositions(n,d):
    if d==1: yield (n,); return
    for i in range(n+1):
        for rest in compositions(n-i,d-1): yield (i,)+rest
groups=tuple(tuple(v for v,x in enumerate(cells) if (x[i],x[j])==r) for i,j in pairs for r in square)
def margins(z): return tuple(z[i]+z[j] for i,j in groups)
def bags():
    by_pair=defaultdict(list)
    for z in compositions(12,8): by_pair[margins(z)].append(z)
    assert sum(map(len,by_pair.values()))==comb(19,7)==50388
    filtered=Counter()
    for p,solutions in by_pair.items():
        for z in solutions:
            holes=[i for i,v in enumerate(z) if v==0]
            assert (min(p)>0 and len(solutions)==1)==(len(holes)==2 and sum(holes)==7)
        if min(p)>0: filtered[len(solutions)]+=1
    assert filtered[1]==4*comb(11,5)==1848
    print("N=12",sum(map(len,by_pair.values())),"tables, positive pair projections by number of joint tables",dict(filtered))
    for s in range(7):
        t=6-s
        pair=(s,t,t,s)
        actual=by_pair.get(pair*3,[])
        predicted=[(s-u,u,u,t-u,u,t-u,t-u,s-t+u) for u in range(max(0,t-s),min(s,t)+1)]
        assert sorted(actual)==sorted(predicted)
        if impl:
            out=impl["bag_report"](schemas,[dict(zip(square,pair)) for _ in range(3)])
            assert out['status']=='checked' and out['pairwise'] and out['solutions']==min(2,len(actual))
        print("s,t",s,t,"exact",len(actual),"M2.BAG",out if impl else "not run")
        if s==2: print('unique boundary table',actual[0])
if __name__=='__main__':
    sets()
    bags()
    if impl: print('M2 set_report and bag_report checks passed')
    print('PASS')
