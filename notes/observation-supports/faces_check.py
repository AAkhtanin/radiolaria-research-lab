"""Check the full-projection claims on labelled binary cubes of dimensions 2 to 4.

Use the graph tests of CHAINS.md and LEAST.md, not enumeration of all paths.
A row is an integer. A mask selects the coordinates that form the key.
"""
from itertools import combinations, permutations


def fibres(rows, mask):
    out = {}
    for v in rows:
        out.setdefault(v & mask, set()).add(v & ~mask)
    return tuple(out.values())


def connected(contexts, x, y):
    """Steps preserve x or y. Empty overlaps impose no condition."""
    left = set(contexts)
    if left:
        todo = [left.pop()]
        while todo:
            v = todo.pop()
            neighbours = {w for w in left if not ((v ^ w) & x) or not ((v ^ w) & y)}
            left -= neighbours
            todo.extend(neighbours)
    return not left


def negative_test(groups, x, y):
    # An edge stores every single-coordinate slice that contains it.
    edges = {}
    keys = range(len(groups))
    for i, j in combinations(keys, 2):
        overlap = groups[i] & groups[j]
        if not connected(overlap, x, y):
            return False
        if overlap:
            edges[i, j] = {(bit, v & bit) for v in overlap for bit in (x, y)}
    # Up to four keys. An induced cycle has exactly its own edges on its vertices.
    for length in range(3, len(groups) + 1):
        for subset in combinations(keys, length):
            if sum(edge in edges for edge in combinations(subset, 2)) != length:
                continue
            for perm in permutations(subset[1:]):
                cycle = (subset[0],) + perm
                labels = [edges.get(tuple(sorted((cycle[i-1], cycle[i]))))
                          for i in range(length)]
                if all(labels) and not set.intersection(*labels):
                    return False
    return True


def graph_tests(rows, bits):
    recovery = boolean = paths = True
    for mask in range(1 << len(bits)):
        groups = fibres(rows, mask)
        if any(a.isdisjoint(b) for a, b in combinations(groups, 2)):
            recovery = False
        for x, y in combinations([b for b in bits if not (b & mask)], 2):
            if not all(connected(g, x, y) for g in groups):
                boolean = False
            if not negative_test(groups, x, y):
                paths = False
    return recovery, boolean, boolean and paths


def census(n):
    bits = [1 << i for i in range(n)]
    cube = set(range(1 << n))
    totals = [0] * 6
    for subset in range(1 << len(cube)):
        rows = {v for v in cube if subset & (1 << v)}
        if any(len({v & ~b for v in rows}) != 1 << (n-1) for b in bits):
            continue
        holes = cube - rows
        distance = min(((u ^ v).bit_count() for u, v in combinations(holes, 2)),
                       default=n+1)
        recovery, boolean, paths = graph_tests(rows, bits)
        unique = len({v.bit_count() % 2 for v in holes}) == 2
        assert distance >= 2
        assert recovery == paths == (len(holes) <= 1)
        assert boolean == (distance >= 3)
        assert not (unique and paths)
        for j, flag in enumerate((True, recovery, boolean, paths, unique, unique and boolean)):
            totals[j] += flag
    return tuple(totals)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("n full recovery boolean paths unique unique+boolean")
    for n, expected in [(2, (7, 5, 5, 5, 0, 0)), (3, (35, 9, 13, 9, 4, 4)),
                        (4, (743, 17, 57, 17, 232, 32))]:
        got = census(n)
        print(n, *got)
        assert got == expected
    print("PASS")
