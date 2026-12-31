"""One orbit of labelled repairs for the eight-row construction.
Run python3 -ISB orbit.py. Standard library only. No file or network I/O.

An edit consists of the unordered input table and the input row whose x
is flipped. The output table is then determined. A witness R, the order
of rows, and class names are not part of the edit. This calculation uses
the support equations directly, independently of the graph criterion.
"""
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

THREE = range(3)
TWO = range(2)
BASE = frozenset((int(k), int(x), int(y)) for k, x, y in
                 '000 010 012 100 101 201 202 212'.split())
FLIP = (0, 1, 2)


def flip(table, row):
    k, x, y = row
    return (table - {row}) | {(k, 1 - x, y)}


def closure(edges):
    # Undirected edges represent a reflexive symmetric relation. Return
    # unordered pairs from its equivalence closure, without the diagonal.
    parts = [{u} for u in range(8)]
    for u, v in edges:
        if parts[u] is not parts[v]:
            merged = parts[u] | parts[v]
            for w in merged:
                parts[w] = merged
    return {pair for pair in combinations(range(8), 2) if pair[1] in parts[pair[0]]}


def classify(rows):
    # None means outside the challenge. Otherwise return the number of
    # counterexamples to the nonpositive implication on this domain.
    fibres = [{(x, y) for k, x, y in rows if k == a} for a in THREE]
    if set.intersection(*fibres) or any(len(A & B) != 1
                                        for A, B in combinations(fibres, 2)):
        return None

    def equality(*fields):
        return {(a, b) for a, b in combinations(range(8), 2)
                if all(rows[a][s] == rows[b][s] for s in fields)}

    i, j, k = equality(0, 1), equality(0, 2), equality(0)
    if closure(i | j) != k:
        return None
    x, y, xy = equality(1), equality(2), equality(1, 2)
    # R fixed at I and J can only link rows that agree on x and y.
    # Three singleton overlaps without a triple give three disjoint pairs.
    assert len(xy) == 3 and len(set().union(*xy)) == 6
    count = 0
    for size in range(4):
        for subset in combinations(xy, size):
            r = set(subset)
            if (closure(r | i) & y == r and closure(r | j) & x == r
                    and closure(r | k) & xy != r):
                count += 1
    return count


def enumerate_repairs():
    outcomes = {}
    for rows in combinations(product(THREE, TWO, THREE), 8):
        count = classify(rows)
        if count is not None:
            outcomes[frozenset(rows)] = count
    edits = {(t, row) for t, n in outcomes.items() if n
             for row in t if outcomes.get(flip(t, row)) == 0}
    return outcomes, edits


def orbit():
    # Rename values within each coordinate independently. The roles of
    # k, x, y are fixed. An x renaming commutes with the binary flip.
    images = set()
    for p, q, s in product(permutations(THREE), permutations(TWO), permutations(THREE)):
        def rename(row):
            k, x, y = row
            return p[k], q[x], s[y]

        images.add((frozenset(map(rename, BASE)), rename(FLIP)))
    return images


def main():
    outcomes, edits = enumerate_repairs()
    images = orbit()
    assert (BASE, FLIP) in edits
    assert len(outcomes) == 756 and sum(n > 0 for n in outcomes.values()) == 540
    assert edits == images and len(edits) == 72
    starts = {t for t, _ in edits}
    ends = {flip(t, row) for t, row in edits}
    assert len(starts) == len(ends) == 72
    assert all(outcomes[t] == 3 for t in starts)
    print('Eligible eight-row tables:', len(outcomes))
    print('Successful directed edits, without witness R:', len(edits))
    print('Distinct inputs:', len(starts))
    print('Distinct outputs:', len(ends))
    print('Coordinate-wise renamings: 3! * 2! * 3! = 72')
    print('Distinct images of the reference edit:', len(images))
    print('Edits outside the reference orbit:', len(edits - images))
    print('Orbit images outside the edit census:', len(images - edits))
    print('Orbits of directed edits: 1')
    print('Counterexample relations per repairable input: 3')
    print('PASS')


if __name__ == '__main__':
    main()
