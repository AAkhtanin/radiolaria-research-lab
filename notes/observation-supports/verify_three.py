"""Direct Boolean-matrix replay, independent of the block operations in check.py."""
from itertools import product
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
def close(E):
    E=list(E)
    for k in range(len(E)):
        for i in range(len(E)):
            if E[i] >> k & 1:
                E[i] |= E[k]
    return tuple(E)
def eq(rows,idx):
    return tuple(sum(1<<j for j,b in enumerate(rows) if all(a[i]==b[i] for i in idx)) for a in rows)
def blend(P,Q,op):
    return tuple(op(x,y) for x,y in zip(P,Q))
def conn(C):
    if not C:return True
    rows=sorted(C)
    return all(v==(1<<len(rows))-1 for v in close(blend(eq(rows,[0]),eq(rows,[1]),int.__or__)))
def run():
    choices=[{u for u in range(4) if (m>>u)&1} for m in range(1,16)]
    counts=Counter()
    for F in product(choices,repeat=3):
        D=[(k,w//2,w%2) for k in range(3) for w in sorted(F[k])]
        n=len(D)
        idn=tuple(1<<k for k in range(n))
        links=[(i,j) for i,a in enumerate(D) for j,b in enumerate(D[:i]) if a[1:]==b[1:]]
        ops=[(eq(D,p),eq(D,q)) for p,q in [([0,1],[2]),([0,2],[1]),([0],[1,2])]]
        def fixed(R,op):
            P,Q=op
            return blend(close(blend(P,R,int.__or__)),Q,int.__and__)==tuple(R)
        bad=False
        for mask in range(1<<len(links)):
            R=list(idn)
            for t,(i,j) in enumerate(links):
                if mask>>t & 1:
                    R[i]|=1<<j; R[j]|=1<<i
            if close(R)!=tuple(R): continue
            counts['tested']+=1
            if all(fixed(R,o) for o in ops[:2]) and not fixed(R,ops[2]): bad=True
        if bad:
            counts['bad']+=1
            if all(conn([divmod(k,2) for k in G]) for G in F):
                counts['rows']+=1
                if all(conn([divmod(k,2) for k in (G&H)]) for i,G in enumerate(F) for H in F[:i]):
                    counts[n]+=1
    assert counts=={'tested':48797,'bad':806,'rows':192,7:24,8:24}, counts
    print('PASS independent matrix replay', counts)
if __name__=='__main__':run()
