"""Least supports, checked directly on every nonempty subtable of the binary cube.
Also exercise a fourth field outside the union of the views.
Run python3 -ISB least.py. Standard library only.
"""
from pathlib import Path
from itertools import combinations, product, combinations_with_replacement
from collections import Counter
from runpy import run_path
if not __debug__:
    raise RuntimeError('Assertions required')
lib=run_path(str(Path(__file__).with_name('cycle_check.py')))
partitions,connected,structural,direct=(lib[x] for x in ('partitions','connected','structural','direct'))
FULL=7
def graph(D,i,j):
    # Use packed tuple values, including the part outside the two views.
    common,first,second,rest=i&j,i&~j,j&~i,FULL&~(i|j)
    fibers={}
    for row in D:
        fibers.setdefault(row&common,set()).add((row&first,row&second,row&rest))
    V=list(fibers.values())
    return all(map(connected,V)),structural(V)=='pass'
def graph_tests(D):
    tests={(i,j):graph(D,i,j) for i,j in combinations(range(8),2)}
    def all_pass(P): return tuple(all(t[s] for t in P) for s in range(2))
    all_tests=all_pass(list(tests.values()))
    local=all_pass([b for (i,j),b in tests.items() if (i&~j).bit_count()==(j&~i).bit_count()==1])
    assert local==all_tests
    return all_tests
def direct_tests(D):
    # Direct, pointwise tests of the two support equations for every partition.
    n=len(D)
    E=[tuple(sum(1<<j for j,y in enumerate(D) if (x^y)&L==0) for x in D)
       for L in range(8)]
    def least(s):
        meet=FULL
        for L in s: meet&=L
        return meet in s
    def fixed(L,R):
        M=E[FULL^L]
        if any(r&~m for r,m in zip(R,M)): return False
        C=[r|e for r,e in zip(R,E[L])]
        for a in range(n):
            for b in range(n):
                if C[b]>>a&1: C[b]|=C[a]
        return all((c&m)==r for r,c,m in zip(R,C,M))
    pos=neg=True
    count=0
    for parts in partitions(tuple(range(n))):
        count+=1
        R=[0]*n
        for b in parts:
            v=sum(1<<i for i in b)
            for i in b: R[i]=v
        positive=[L for L in range(8) if all(e&~r==0 for r,e in zip(R,E[L]))]
        nonpositive=[L for L in range(8) if fixed(L,R)]
        if not least(positive): pos=False
        if not least(nonpositive): neg=False
    return pos,neg,count

def cube():
    total=0
    all_counts=Counter()
    exc=set()
    for n in range(1,9):
        results=Counter()
        for rows in combinations(range(8),n):
            pos,neg,count=direct_tests(rows)
            total+=count
            assert (pos,neg)==graph_tests(rows), rows
            results['tables']+=1
            results['positive']+=pos
            results['nonpositive']+=neg
            results['both']+=pos and neg
            if pos and not neg:
                exc.add(tuple(sorted(set(range(8))-set(rows))))
                print('positive only',sorted(''.join(str((i>>a)&1) for a in range(3)) for i in rows))
        print(n,dict(results))
        all_counts.update(results)
    print('cube totals',dict(all_counts))
    assert exc=={(0,7),(1,6),(2,5),(3,4)}
    assert (all_counts['tables'],all_counts['positive'],all_counts['both'])==(255,131,127)
    print('total table-partition pairs',total)
    assert total==21146

def hidden():
    for r,expected in [('1011',False),('1010',True)]:
        rows=['0000','0010','0111','1000',r,'1111']
        table=[set() for _ in range(2)]
        for a in rows: table[int(a[0])].add(tuple(a[1:]))
        assert all(map(connected,table))
        n,bad=direct(table)
        assert (not bad)==expected==(structural(table)=='pass')
        print('hidden bit',r,'candidates',n,'failures',bad)
        # Direct check of the same witness on stable row indices.
        base={(0,3),(3,0)}|{(i,i) for i in range(6)}
        def extra(L):
            join=base|{(i,j) for i in range(6) for j in range(6)
                       if all(rows[i][a]==rows[j][a] for a in L)}
            while True:
                more={(i,j) for i,k in join for l,j in join if k==l}
                if more<=join: break
                join.update(more)
            return {(i,j) for i,j in join-base if i<j and
                    all(rows[i][a]==rows[j][a] for a in range(4) if a not in L)}
        added=[extra(L) for L in ((0,1),(0,2),(0,))]
        assert added==([{(1,4)},set(),{(1,4),(2,5)}] if expected else [set(),set(),{(2,5)}])
def residual():
    # All labelled binary contexts (x,y,z), two present keys, full xyz equality.
    C=list(product(range(2),repeat=3))
    choices=[{c for i,c in enumerate(C) if mask>>i&1} for mask in range(1,256)]
    totals=Counter()
    for a,b in combinations_with_replacement(range(255),2):
        mult=1 if a==b else 2
        D=[choices[a],choices[b]]
        n,bad=direct(D)
        assert (not bad)==(structural(D)=='pass')
        totals['tables']+=mult
        totals['candidate relations']+=mult*n
        totals['failing tables']+=mult*bool(bad)
        flat=[{t[:2] for t in d} for d in D]
        totals['flattening changes verdict']+=mult*((not bad)!=(structural(flat)=='pass'))
    print('binary k,x,y,z, nonpositive test',dict(totals))
    assert totals['tables']==65025
    for flip in ('012','002'):
        base=['000','010',flip,'100','101','201','202','212']
        failures=0
        for z in product((0,1),repeat=len(base)):
            D=[set() for _ in range(3)]
            for (k,x,y),v in zip(base,z):
                D[int(k)].add((int(x),int(y),v))
            n,bad=direct(D)
            assert (not bad)==(structural(D)=='pass')
            failures+=bool(bad)
        print('row',flip,'with binary z, failing assignments out of 256',failures)
if __name__=='__main__':
    cube()
    hidden()
    residual()
    print('PASS')
