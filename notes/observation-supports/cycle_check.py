"""Finite support transfer on restricted rows. Run python3 -ISB cycle_check.py.
No dependencies. Tests all binary x,y domains on 2, 3 and 4 present keys,
with a multiplicity for relabelings, and a few hand-built nonbinary controls.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def connected(C):
    if not C:
        return True
    seen = {next(iter(C))}
    while True:
        more = {b for b in C if any(a[0] == b[0] or a[1] == b[1] for a in seen)}
        if more == seen:
            return len(seen) == len(C)
        seen = more

def structural(D):
    """Every nonempty overlap connected and every induced cycle covered
    by one fixed x or one fixed y. The other coordinates may vary by edge."""
    V = range(len(D))
    overlap = {(i,j): D[i] & D[j] for i,j in combinations(V,2) if D[i] & D[j]}
    if not all(map(connected,overlap.values())):
        return 'overlap'
    for size in range(3,len(D)+1):
        for U in combinations(V,size):
            links = [e for e in combinations(U,2) if e in overlap]
            if len(links) != size or any(sum(i in e for e in links)!=2 for i in U):
                continue
            seen = {U[0]}
            for _ in range(size):
                seen.update(v for e in links if seen.intersection(e) for v in e)
            if len(seen) != size:
                continue
            if not any(set.intersection(*[{c[t] for c in overlap[e]} for e in links])
                       for t in (0,1)):
                return 'cycle'
    return 'pass'

def partitions(points):
    """Enumerate all equivalences on the indices in one context."""
    if not points:
        yield ()
        return
    first = points[0]
    for rest in partitions(points[1:]):
        yield ((first,),) + rest
        for j,b in enumerate(rest):
            yield rest[:j]+((first,)+b,)+rest[j+1:]

def direct(D):
    """Direct equivalence lattice test with union-find on D.
    Simultaneous premises force R within individual (x,y[,z]) contexts."""
    rows = [(k,)+c for k,d in enumerate(D) for c in sorted(d)]
    n = len(rows)
    def blocks(cols):
        out = {}
        for i,r in enumerate(rows):
            out.setdefault(tuple(r[c] for c in cols), []).append(i)
        return tuple(tuple(a) for a in out.values())
    contexts = blocks(range(1,len(rows[0])))
    def op(L):
        groups = blocks(L)
        complement = blocks([i for i in range(len(rows[0])) if i not in L])
        pairs = [p for b in complement for p in combinations(b,2)]
        base = list(range(n))
        for b in groups:
            for i in b:
                base[i] = b[0]
        return base,pairs
    I,J,K = map(op, ((0,1),(0,2),(0,)))
    def fixed(R,op):
        base,pairs = op
        parent = base[:]
        def root(i):
            while i != parent[i]:
                i = parent[i]
            return i
        for i,j in enumerate(R):
            if i!=j:
                parent[root(i)] = root(j)
        return all(R[i]==R[j] or root(i)!=root(j) for i,j in pairs)
    count = bad = 0
    for parts in product(*(partitions(g) for g in contexts)):
        count += 1
        R = list(range(n))
        for part in parts:
            for b in part:
                for i in b:
                    R[i] = b[0]
        if fixed(R,I) and fixed(R,J) and not fixed(R,K):
            bad += 1
    return count,bad

def census(n):
    C = list(product((0,1), repeat=2))
    choices = [{c for i,c in enumerate(C) if mask>>i&1} for mask in range(1,16)]
    totals = Counter()
    for a in combinations_with_replacement(range(15), n):
        mult = factorial(n)//prod(factorial(m) for m in Counter(a).values())
        D = [choices[i] for i in a]
        prediction = structural(D)
        count,bad = direct(D)
        assert bool(bad)==(prediction!='pass'), (D,prediction,bad)
        totals['domains']+=mult
        totals['equivalences']+=mult*count
        totals['failing equivalences']+=mult*bad
        if bad:
            totals['bad domains']+=mult
            totals[prediction]+=mult
            if all(map(connected,D)):
                totals['bad despite connected rows']+=mult
                if prediction=='cycle':
                    totals['bad despite connected rows and overlaps']+=mult
    assert totals['domains']==15**n
    assert (totals["equivalences"], totals["bad domains"], totals["cycle"],
            totals["bad despite connected rows and overlaps"]) == {
        2: (594,18,0,0), 3: (48797,806,120,48), 4: (7112803,21172,4008,1752)
    }[n]
    print(n,'present keys, binary x,y, labelled totals',dict(totals),flush=True)

def one_bit():
    """For the same two blocks, give the precise new pairs for I, J, K."""
    for changed in ("012","002"):
        rows = ["000", "010", changed, "100", "101", "201", "202", "212"]
        base = {("000","100"), ("101","201")}
        def extra(L):
            edges = base | {(a,b) for a,b in combinations(rows,2)
                              if all(a[i]==b[i] for i in L)}
            rel = edges | {(b,a) for a,b in edges} | {(a,a) for a in rows}
            while True:
                longer = {(a,d) for a,b in rel for c,d in rel if b==c}
                if longer <= rel:
                    break
                rel |= longer
            return sorted((a,b) for a,b in rel - base if a<b and
                          all(a[i]==b[i] for i in range(3) if i not in L))
        found = [extra(L) for L in ((0,1),(0,2),(0,))]
        expected = [[],[],[("012","212")]] if changed=="012" else [
            [("002","202")],[],[("002","202")]]
        assert found==expected
        print(changed, "additional pairs for I, J, K", found, flush=True)

def controls():
    for name,D,expected in [
        ('012 - before',[{(0,0),(1,0),(1,2)}, {(0,0),(0,1)}, {(0,1),(0,2),(1,2)}],False),
        ('002 - after', [{(0,0),(1,0),(0,2)}, {(0,0),(0,1)}, {(0,1),(0,2),(1,2)}],True),
        ('triangle minus',[{(0,0),(0,1)}, {(0,0),(1,0),(1,1)}, {(0,1),(1,1)}],False),
        ('triangle plus',[{(0,i),(0,(i+1)%3),(1,i)} for i in range(3)],True),
        ('square minus',[{(0,0),(0,1)}, {(0,0),(1,0)}, {(1,0),(1,1)}, {(1,1),(0,1)}],False),
        ('square plus',[{(0,i),(0,(i+1)%4),(1,i)} for i in range(4)],True)
    ]:
        assert all(map(connected,D))
        count,bad = direct(D)
        assert (not bad)==expected==(structural(D)=='pass')
        print(name,'candidate equivalences',count,'failures',bad,flush=True)

if __name__=='__main__':
    one_bit()
    controls()
    for n in (2,3,4):
        census(n)
    print("PASS")
