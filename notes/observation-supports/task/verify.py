"""Offline verifier for the eight-row construction. Standard library only."""
from itertools import combinations, product
import json
from pathlib import Path
import sys

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def obj(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), 'duplicate key')
    return d

def invalid(_):
    raise ValueError('integer values only')

def integers(a, n, limit):
    return (type(a) is list and len(a) == n and
            all(type(i) is int and 0 <= i < limit for i in a))

def eq(rows, cols):
    return {(a,b) for a,b in product(range(8),repeat=2)
            if all(rows[a][i] == rows[b][i] for i in cols)}

def join(P,Q):
    T = P | Q
    for v in range(8):
        T |= {(i,j) for i in range(8) if (i,v) in T
                   for j in range(8) if (v,j) in T}
    return T

def ops(rows):
    require(len(set(rows)) == 8, 'rows must be distinct')
    sets = [{r[1:] for r in rows if r[0] == k} for k in range(3)]
    require(all(sets), 'missing key')
    require(not set.intersection(*sets), 'triple overlap')
    require(all(len(a & b) == 1 for a,b in combinations(sets,2)), 'overlap size')
    P = [eq(rows,L) for L in ((0,1),(0,2),(0,))]
    Q = [eq(rows,L) for L in ((2,),(1,),(1,2))]
    require(join(P[0],P[1]) == P[2], 'disconnected fibre')
    return P,Q

def evaluate(R,pq):
    return [join(R,a) & b for a,b in zip(*pq)]

def grade(data):
    require(type(data) is dict and set(data)=={'answer'}, 'outer schema')
    m = data['answer']
    require(type(m) is dict and set(m)=={'rows','labels','flip','extra'}, 'answer schema')
    rows, labels, i, pair = (m[k] for k in ('rows','labels','flip','extra'))
    require(type(rows) is list and len(rows)==8 and
            all(integers(r,3,3) and r[1]<2 for r in rows), 'row schema')
    require(integers(labels,8,8) and integers([i],1,8) and
            integers(pair,2,8) and pair[0]!=pair[1], 'index or label')
    rows = list(map(tuple,rows))
    before = ops(rows)
    R = {(u,v) for u,v in product(range(8),repeat=2) if labels[u]==labels[v]}
    ni,nj,nk = evaluate(R,before)
    require(ni==nj==R, 'first relation fails a premise')
    require(tuple(pair) in nk - R, 'missing added pair')
    k,x,y = rows[i]
    rows[i] = k,1-x,y
    after = ops(rows)
    # Both premises force equality on (x,y). All common contexts are
    # doubletons and disjoint by the overlap checks. This exhausts all R.
    edges = [(u,v) for u,v in after[1][2] if u<v]
    require(len(edges)==3, 'expected three shared contexts')
    for mask in range(8):
        S = {(u,u) for u in range(8)}
        for j,(u,v) in enumerate(edges):
            if mask >> j & 1:
                S.update(((u,v),(v,u)))
        ni,nj,nk = evaluate(S,after)
        require(not (ni==nj==S and nk!=S), 'second domain still fails transfer')

def main():
    try:
        require(len(sys.argv)==1,'unexpected arguments')
        with Path('candidate.json').open('rb') as f:
            raw = f.read(4097)
        require(len(raw)<=4096,'oversize')
        data = json.loads(raw.decode('utf-8'), object_pairs_hook=obj,
                          parse_float=invalid, parse_constant=invalid)
        grade(data)
        result = dict(score=1,feedback='accepted')
    except (OSError, ValueError, RecursionError) as e:
        result = dict(score=0,feedback=str(e) if type(e) is ValueError else 'unreadable candidate')
    print(json.dumps(result))

if __name__=='__main__':
    main()
