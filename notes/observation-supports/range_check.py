"""Exact checks for RANGE.md, THREE-LINES.md and COUNTS.md. Standard library only."""
from collections import Counter, defaultdict
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("Checks require assertions")

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for v in range(n + 1):
            for tail in compositions(n-v, k-1):
                yield (v,)+tail

# Axes occur in binary order 000,...,111. Each extra plane contains
# three different lines. Direct sums add all the displayed dimensions.
def reports(N, t, planes=0):
    u,z,y,k,x,j,i,h = t
    assert sum(t)+2*planes == N
    return (x+i+j+h+planes, y+i+k+h+planes, z+j+k+h+planes, i+h,j+h,k+h)

def pairs(N,w):
    a,b,c,p,q,r=w
    return tuple((N-i-j+d,j-d,i-d,d) for i,j,d in ((a,b,p),(a,c,q),(b,c,r)))

def inputs(N):
    def ints(a,b):
        return range(max(0,a+b-N),min(a,b)+1)
    for a,b,c in product(range(N+1),repeat=3):
        for p,q,r in product(ints(a,b),ints(a,c),ints(b,c)):
            yield a,b,c,p,q,r

def bounds(N,w):
    a,b,c,p,q,r=w
    return max(0,p+q-a,p+r-b,q+r-c),min(p,q,r),N-a-b-c+p+q+r

def signed_width(N,laws):
    m=min(map(min,laws))
    for x,y,z in product([0],range(2),range(2)):
        dis=sum((u[1]+u[2] if i==j else u[0]+u[3])
                for u,(i,j) in zip(laws,((x,y),(x,z),(y,z))))
        assert dis%2 == 0
        m=min(m,N-dis//2)
    return m

def census(N):
    ordinary,geo=defaultdict(set),defaultdict(set)
    for d in range(N//2+1):
        for t in compositions(N-2*d,8):
            w=reports(N,t,d)
            geo[w].add((t[7],d))
            if not d:
                ordinary[w].add(t[7])
    out=Counter()
    exceptional=Counter()
    count=0
    total=0
    for w in inputs(N):
        count+=1
        a,b,c,p,q,r=w
        L,U,S=bounds(N,w)
        laws=pairs(N,w)
        assert ordinary.get(w,set())==set(range(L,min(U,S)+1))
        expected={(h,d) for h in range(L,U+1)
                  for d in range(max(0,h-S),min(a-p-q,b-p-r,c-q-r)+h+1)}
        assert geo.get(w,set())==expected
        m=signed_width(N,laws)
        assert m==min(U,S)-L
        if min(map(min,laws))>0:
            total+=1
            out[m]+=1
            if m==0:
                exceptional[U-L]+=1
                assert (S==L==0)==(U>L)
    def C(n,k):
        return comb(n,k) if n>=k else 0
    for m in range(-N,N+1):
        v=N-4*m
        expected=(4*C(N+2*m-1,5) if m<=0 else
                  C(v+7,7)-2*C(v+3,7)+C(v-1,7))
        assert out[m]==expected
    assert sum(exceptional.values())-exceptional[0]==C(N-1,5)
    assert sum(map(len,ordinary.values()))==C(N+7,7)
    print('N',N,'consistent',count,'positive',total,'unique',out[0],
          'variable h',out[0]-exceptional[0])
    if N==12:
        print('Positive, by signed width',sorted(out.items()))
        print('Unique positive, by U-L',sorted(exceptional.items()))
        assert out[0]==1848 and out[0]-exceptional[0]==462

# Independent test of actual vector spaces over F2. Bit j marks vector j.
def extend(W,v):
    other=0
    tmp=W
    while tmp:
        bit=tmp & -tmp
        other |= 1 << ((bit.bit_length()-1)^v)
        tmp-=bit
    return W | other

def span(*basis):
    W=1
    for v in basis:
        W=extend(W,v)
    return W

def dim(W):
    size=W.bit_count()
    assert size>0 and not size & (size-1)
    return size.bit_length()-1

def spaces(N):
    found={1}
    for v in range(1,2**N):
        found.update({extend(W,v) for W in found if not (W>>v)&1})
    return found

def profile(A,B,C):
    return tuple(map(dim,(A,B,C,A&B,A&C,B&C))),dim(A&B&C)

def check_spaces(N):
    seen=defaultdict(set)
    sub=spaces(N)
    for A,B,C in product(sub, repeat=3):
        w,h=profile(A,B,C)
        seen[w].add(h)
    for w in inputs(N):
        L,U,_=bounds(N,w)
        assert seen.get(w,set())==set(range(L,U+1))
    print('F2 dimension',N,'spaces',len(sub),'ordered triples',len(sub)**3)

def examples():
    a,b,c,p,q,r=[1<<i for i in range(6)]
    A,B=span(a,p,q),span(b,p,r)
    C0,C1=span(c,q,r),span(c,p,q^r)
    assert profile(A,B,C0)==((3,3,3,1,1,1),0)
    assert profile(A,B,C1)==((3,3,3,1,1,1),1)
    assert all(profile(A,B,C)[1]==h for C,h in [(C0,0),(C1,1)])
    # Actual direct sums in twelve dimensions. X and Y have disjoint blocks.
    def direct(X,Y):
        return sum(X << (i*64) for i in range(64) if (Y>>i)&1)
    stats=[]
    for C in (span(c,r,q^b),C0,C1,span(c,p,q)):
        w,h=profile(direct(A,A),direct(B,B),direct(C0,C))
        L,U,S=bounds(12,w)
        laws=pairs(12,w)
        assert laws[0]==laws[2]==(2,4,4,2)
        stats.append((laws[1],max(0,min(U,S)-L+1),h,h<=S))
    assert stats==[((1,5,5,1),0,0,False),((2,4,4,2),1,0,True),
                   ((2,4,4,2),1,1,False),((3,3,3,3),2,1,True)]
    print('F2 dimension 12, AC / count / h / representable',stats)

if __name__=='__main__':
    examples()
    for n in range(1,5):
        check_spaces(n)
    for n in range(1,13):
        census(n)
    print('PASS')
