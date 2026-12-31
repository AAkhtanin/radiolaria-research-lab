"""Reproduce the finite calculations with the Python standard library alone.
Slots are ordered (k, x, y). A row is a length-three string. No network or writes.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Enable assertions")

def partition(rows, key):
    groups = {}
    for a in rows:
        groups.setdefault(key(a), set()).add(a)
    return tuple(map(frozenset, groups.values()))

def equal(rows, fields):
    return partition(rows, lambda row: tuple(row[i] for i in fields))

def join(*ps):
    blocks=[]
    for cells in ps:
        for b in cells:
            merged=set(b)
            for old in blocks[:]:
                if old & merged:
                    blocks.remove(old)
                    merged.update(old)
            blocks.append(frozenset(merged))
    return frozenset(blocks)

def meet(p,q):
    return frozenset(a & b for a,b in product(p,q) if a & b)

def pairs(P):
    return sorted( (a,b) for B in P for a,b in combinations(sorted(B),2) )

I,J,K = (0,1),(0,2),(0,)
def closure(rows,R,L):
    return meet(join(R,equal(rows,L)),equal(rows,set(range(3))-set(L)))

def test(name,rows,links,expected):
    R=join(equal(rows,(0,1,2)),links)
    assert set().union(*R)==set(rows)
    assert join(equal(rows,I),equal(rows,J))==frozenset(equal(rows,K))
    assert closure(rows,R,I)==closure(rows,R,J)==R
    assert set(pairs(closure(rows,R,K)))-set(pairs(R))==set(expected)
    print(name,'rows',sorted(rows),'R',pairs(R),'additional pairs',expected)

def partitions(V):
    if not V: yield (); return
    a=V[0]
    for p in partitions(V[1:]):
        yield (frozenset([a]),)+p
        for i,B in enumerate(p):
            yield p[:i]+(B|{a},)+p[i+1:]

def connected(V):
    if not V: return True
    return len(join(equal(V,(0,)),equal(V,(1,))))==1

def census(n):
    # Each of the n k-values must occur. Domains are labelled, no symmetries divided out.
    choices = [{c for j,c in enumerate(['00','01','10','11']) if m>>j&1} for m in range(1,16)]
    result=Counter()
    for family in product(choices,repeat=n):
        d=tuple(str(k)+c for k,F in enumerate(family) for c in sorted(F))
        P=join(equal(d,I),equal(d,J))==frozenset(equal(d,K))
        assert P==all(connected(V) for V in family)
        common=[V&W for V,W in combinations(family,2)]
        H=all(connected(V) for V in common)
        fail=False
        # All candidate relations refine equality outside K, so enumerate a
        # partition of the visible k-values independently at each context.
        for pieces in product(*(tuple(partitions(sorted(B))) for B in equal(d,(1,2)))):
            R=frozenset(b for piece in pieces for b in piece)
            result['candidates']+=1
            if closure(d,R,I)==R and closure(d,R,J)==R and closure(d,R,K)!=R:
                fail=True
        if n==2: assert fail==(not H)
        if n==3 and H and (not all(common) or set.intersection(*family)): assert not fail
        result['domains']+=1
        if P: result['row_connected']+=1
        if fail: result['fail']+=1
        if fail and P: result['row_connected_but_fail']+=1
        if fail and H and P:
            result['row_and_pair_connected_but_fail']+=1
            result['size_'+str(len(d))]+=1
    print('k values',n,dict(sorted(result.items())))
    return result

def case_study():
    def book(n,g):
        mass=60*210*297*g+110_000_000
        cap=min(20,11_600_000_000//mass)
        b=-(-n//cap)
        w=-(-(n*mass+400_000_000*b)//1_000_000_000)
        return b,w,10*n+7+5*b+w+233*(b>8)
    def enough(rows,i,threshold):
        sets={}
        for row in rows:
            sets.setdefault(row[i],set()).add(row[-1]<=threshold)
        return all(len(v)==1 for v in sets.values())
    counts=Counter()
    for n in range(1,161):
        rows=[book(n,g) for g in range(130,180)]
        for threshold in sorted(set(p for b,w,p in rows))[:-1]:
            counts[enough(rows,0,threshold),enough(rows,1,threshold)]+=1
        if n in (119,120):
            assert enough(rows,0,1530) and enough(rows,1,1530)==(n==120)
            assert len({p<=1530 for b,w,p in rows})==2
            print(n,'books, g=177,178:',book(n,177),book(n,178))
    assert counts=={(True,False):45,(False,True):2264,(True,True):195}
    print('2504 cuts: boxes only 45, kg only 2264, either 195')

def boolean_census():
    rows=list(product((0,1),repeat=3))
    masks=[tuple(i for i in range(3) if a>>i&1) for a in range(8)]
    allpairs=list(combinations(range(8),2))
    failed=bad_domains=tot=0
    for bits in range(1,256):
        D=[x for i,x in enumerate(rows) if bits>>i&1]
        parts=[equal(D,L) for L in masks]
        # Independent direct Boolean enumeration via bit masks of all Boolean functions.
        sufficient=[]
        for p in parts:
            sufficient.append({sum(1<<D.index(row) for B,t in zip(p,select) if t for row in B)
                               for select in product((False,True),repeat=len(p))})
        bad=0
        for i,j in allpairs:
            graph=join(parts[i],parts[j])==frozenset(parts[i&j])
            direct=(sufficient[i]&sufficient[j])<=sufficient[i&j]
            assert graph==direct
            tot+=1; bad+=not graph
        bad_domains+=bool(bad); failed+=bad
    assert (tot,failed,bad_domains)==(7140,384,124)
    print('Boolean transfer: 7140 pairs, 384 failures across 124 domains')

if __name__=='__main__':
    case_study()
    boolean_census()
    test('Two keys','000 001 011 100 110 111'.split(),[('000','100')],[('011','111')])
    test('Three keys','000 001 100 110 111 201 211'.split(),[('000','100'),('111','211')],[('001','201')])
    two=census(2)
    assert two['domains']==225 and two['fail']==18 and two['row_connected_but_fail']==4
    three=census(3)
    assert (two['candidates'],two['row_connected'])==(594,169)
    assert tuple(three[k] for k in ('domains','candidates','fail','row_connected',
           'row_connected_but_fail','row_and_pair_connected_but_fail','size_7','size_8')) == (
           3375,48797,806,2197,192,48,24,24)
    print('PASS')
