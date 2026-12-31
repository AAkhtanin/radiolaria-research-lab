"""Check the fixed-N repair by exhaustive enumeration in dimension units."""
from collections import defaultdict
from itertools import product

def compose(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for x in compose(n-i,k-1):
                yield (i,)+x

def profiles(n):
    for d in range(n//2+1):
        for g,z,y,k,x,j,i,h in compose(n-2*d,8):
            abc = (x+i+j+h+d, y+i+k+h+d, z+j+k+h+d)
            yield abc,(i+h, j+h, k+h),h,g,d

def census(n):
    ordinary=defaultdict(dict)
    for abc,pqr,h,g,d in profiles(n):
        if not d:
            ordinary[abc].setdefault(pqr,set()).add((h,g))
    cases=impossible=0
    for abc,pqr,h,g,d in profiles(n):
        candidates=ordinary[abc]
        s=n-sum(abc)+sum(pqr)
        assert d==h+g-s
        expected=(max(0,-s),max(0,h-s),d)
        best=[n+1]*3
        # Fixed singleton counts mean a shift of m in one pair costs
        # 2*abs(m)/n in total variation on that pair.
        for pq2, corners in candidates.items():
            cost=sum(abs(i-j) for i,j in zip(pqr,pq2))
            possible=(True,any(t==h for t,u in corners),(h,g) in corners)
            for i,ok in enumerate(possible):
                if ok: best[i]=min(best[i],cost)
        assert tuple(best)==expected
        for i,m in enumerate(expected):
            p,q,r=pqr
            corners=candidates[p,q+m,r]
            if i==1: assert any(t==h for t,u in corners)
            if i==2: assert (h,g) in corners
            if i==0 and s<0: assert corners=={(0,0)}
        if pqr in candidates:
            assert min(abs(t-h)+abs(u-g) for t,u in candidates[pqr])==d
        cases+=1
        impossible+=s<0
    print(n,cases,impossible)

if __name__=='__main__':
    if not __debug__: raise ValueError('Enable assertions.')
    for n in range(1,11):
        census(n)
