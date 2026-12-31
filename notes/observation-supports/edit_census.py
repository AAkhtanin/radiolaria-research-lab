"""Direct enumeration of the challenge under set semantics, no cycle test.
Run python3 -ISB edit_census.py. Row order and class names carry no weight.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def close(E):
    m=[sum(int(b)<<j for j,b in enumerate(line)) for line in E]
    for k in range(len(m)):
        for i in range(len(m)):
            if m[i] & (1<<k):
                m[i] |= m[k]
    return m

def analyse(rows):
    # Verify the domain directly, then check the 8 possible context partitions.
    F=[{r[1:] for r in rows if r[0]==key} for key in range(3)]
    if set.intersection(*F) or any(len(a & b)!=1 for a,b in combinations(F,2)):
        return None
    def same(columns):
        return [[all(a[c]==b[c] for c in columns) for b in rows] for a in rows]
    ix,jy,k=map(same,[(0,1),(0,2),(0,)])
    if close([[p or q for p,q in zip(l,r)] for l,r in zip(ix,jy)])!=close(k):
        return None
    edges=[(i,j) for i,j in combinations(range(len(rows)),2) if rows[i][1:]==rows[j][1:]]
    assert len(edges)==3
    misses=[]
    for mask in range(8):
        links=[e for bit,e in enumerate(edges) if mask>>bit&1]
        test=[]
        for P,cols in ((ix,(2,)),(jy,(1,)),(k,(1,2))):
            s=[a[:] for a in P]
            for i,j in links:
                s[i][j]=s[j][i]=True
            m=close(s)
            test.append([(i,j) for i,j in combinations(range(len(rows)),2)
                         if (i,j) not in links and m[i]>>j&1 and
                         all(rows[i][c]==rows[j][c] for c in cols)])
        if not test[0] and not test[1] and test[2]:
            labels=list(range(len(rows)))
            for i,j in links:
                labels[j]=i
            misses.append((labels,test[2][0]))
    return misses

def census():
    verify=runpy.run_path(str(Path(__file__).parent/'task'/'verify.py'))['grade']
    U=tuple(product(range(3),range(2),range(3)))
    checks=0
    for size,expected in [(6,(12,0,0,0,0,0)),(7,(72,72,0,0,0,0)),(8,(216,540,72,72,288,0))]:
        domains={}
        for rows in combinations(U,size):
            misses=analyse(rows)
            if misses is not None:
                domains[rows]=misses
        counts=Counter()
        for rows,misses in domains.items():
            for i,(k,x,y) in enumerate(rows):
                end=tuple(sorted(rows[:i]+((k,1-x,y),)+rows[i+1:]))
                if end not in domains:
                    continue
                counts[bool(misses),bool(domains[end])]+=1
                if size==8:
                    for labels,pair in misses:
                        candidate=dict(rows=list(map(list,rows)),flip=i,
                                       labels=labels,extra=list(pair))
                        try:
                            verify(dict(answer=candidate))
                            accepted=True
                        except ValueError as e:
                            assert str(e)=='second domain still fails transfer'
                            accepted=False
                        assert accepted== (not domains[end])
                        checks+=1
        bad=sum(bool(a) for a in domains.values())
        actual=(len(domains)-bad,bad,counts[True,False],counts[False,True],
                counts[True,True],counts[False,False])
        assert actual==expected,actual
        print('rows',size,'(pass, fail, fail->pass, pass->fail, fail->fail, pass->pass)',actual)
    print("Candidate/flip pairs checked against task verifier:",checks)
    print("PASS")
if __name__=='__main__':
    census()
