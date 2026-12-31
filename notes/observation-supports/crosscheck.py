"""Finite analogue of Definition 3.2 in ULAM.AI (2026), p. 8.
Run python3 -ISB crosscheck.py. Only Python's standard library is used.
Coordinates are (k,x,y). Relations use ordered pairs and include the diagonal.
"""
from itertools import product,combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def equality(D, cols):
    return {(a,b) for a,b in product(D,repeat=2)
            if all(a[i] == b[i] for i in cols)}

def join(R,S):
    """Transitive closure of the union of two equivalence relations."""
    T = R | S
    while True:
        V = T | {(a,d) for a,b in T for c,d in T if b == c}
        if V == T: return T
        T = V

def negative(D, R, fields):
    outside = set(range(3))-fields
    return join(R,equality(D,fields)) & equality(D,outside)

def pairs(R):
    return sorted((a,b) for a,b in R if a < b)

D = ('000','001','011','100','110','111')
I, J = {0,1}, {0,2}
K = I & J
R = equality(D,set(range(3))) | {('000','100'),('100','000')}
assert join(R,R) == R
assert join(equality(D,I),equality(D,J)) == equality(D,K)
assert negative(D,R,I) == negative(D,R,J) == R
assert pairs(negative(D,R,K) - R) == [('011','111')]
print('Row connectivity at fixed k holds.')
for name, fields in [('I',I), ('J',J), ('K',K)]:
    print(name, pairs(negative(D,R,fields)))
print('The nonpositive-time condition holds for I and J and fails for K.')

def subsets(pool):
    V = sorted(pool)
    return (set(v) for n in range(len(V) + 1) for v in combinations(V,n))

def connected(contexts):
    if not contexts: return True
    seen = {min(contexts)}
    while True:
        T = {a for a in contexts if any(a[0]==b[0] or a[1]==b[1] for b in seen)}
        if T == seen: return seen == contexts
        seen = T

def census():
    # k is binary. Any R satisfying both negative-time support equations
    # must be contained in equality outside K, so each class has size <= 2.
    # Its nontrivial pairs correspond to a subset of common contexts.
    count = tries = failures = joint = 0
    histogram = {}
    for domain in subsets({''.join(x) for x in product('01', repeat=3)}):
        if not domain: continue
        count += 1
        D0, D1 = [{a[1:] for a in domain if a[0]==k} for k in '01']
        H = D0 & D1
        pos = join(equality(domain,I),equality(domain,J)) == equality(domain,K)
        assert pos == (connected(D0) and connected(D1))
        neg = True
        for A in subsets(H):
            tries += 1
            rel = equality(domain,{0,1,2}) | {(k+e,j+e) for k,j in [('0','1'),('1','0')] for e in A}
            if negative(domain,rel,I)==negative(domain,rel,J)==rel:
                if negative(domain,rel,K)!=rel: neg = False
        assert neg == connected(H)
        if not neg: failures += 1
        if pos and not neg:
            joint += 1
            histogram[len(domain)] = histogram.get(len(domain),0) + 1
    print('Nonempty binary domains:', count, '| candidate relations:', tries)
    print('Negative condition can fail:', failures)
    print('Positive identity holds, negative condition can fail:', joint, '| by domain size:', histogram)

census()
