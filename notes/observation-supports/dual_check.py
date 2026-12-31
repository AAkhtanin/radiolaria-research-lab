"""Compare two actual sets of subspaces over F2 and the full sets of joint counts."""
from itertools import product
from collections import Counter, defaultdict
from pathlib import Path
import runpy
if not __debug__:
    raise RuntimeError("Enable assertions")
source = runpy.run_path(str(Path(__file__).with_name('range_check.py')))
dim, span, spaces = (source[s] for s in ('dim', 'span', 'spaces'))
compositions, reports, profile = (source[s] for s in ('compositions', 'reports', 'profile'))

def annihilator(A,n):
    rows = [v for v in range(2**n) if A >> v & 1]
    return sum(1 << v for v in range(2**n)
               if all((v & w).bit_count()%2 == 0 for w in rows))

def test(n):
    laws=defaultdict(dict)
    for t in compositions(n,8):
        w=reports(n,t)
        assert t[7] not in laws[w]
        laws[w][t[7]]=t
    sub=spaces(n)
    perp={x:annihilator(x,n) for x in sub}
    assert all(perp[perp[x]]==x for x in sub)
    counts=Counter()
    for A,B,C in product(sub,repeat=3):
        w,h=profile(A,B,C)
        wd,g=profile(perp[A],perp[B],perp[C])
        d=dim((sums[A,B]) & C)-dim(sums[A&C,B&C])
        assert h+g-d == n-sum(w[:3])+sum(w[3:])
        row=laws.get(w,{}).get(h)
        dual=laws.get(wd,{}).get(g)
        assert bool(row)==(d<=g) and bool(dual)==(d<=h)
        if row and dual:
            rev=dual[::-1]
            assert reports(n,rev)==w
            assert (row==rev)==(d==0)
            assert sum(abs(a-b) for a,b in zip(row,rev))==8*d
            assert (all(a*b==0 for a,b in zip(row,rev)))==(n==4*d)
            counts['equal' if row==rev else 'different']+=1
        counts['total']+=1
    print(n, counts['total'], counts['equal'], counts['different'])
    return laws

if __name__=='__main__':
    print('F2 dimension / ordered triples / both pass and agree / both pass and differ')
    for n in range(1,5):
        sub=spaces(n)
        sums={(x,y):perp for x in sub for y in sub
              for perp in [span(*(i for i in range(2**n) if (x|y)>>i & 1))]}
        L=test(n)
    abc=span(1,2),span(1,4),span(1,6)
    W,H=profile(*abc)
    V,G=profile(*(annihilator(x,4) for x in abc))
    assert W==V==(2,2,2,1,1,1) and H==G==1
    print('Primal',L[W][H])
    print('Dual in primal labels',L[V][G][::-1])
    print('PASS')
