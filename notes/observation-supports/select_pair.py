"""Select and interpret a row-membership question from two pair reports.

Python 3.11+, standard library. Promise: one of the 64 report triples of ASK.md.
The family construction sees the three reports. The selectors see just two
two-field projections. Decisions concern supports on the set of occupied rows.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

ROWS = tuple(f"{i:04b}" for i in range(16))  # kxyz
PAIRS = ("kx", "ky", "kz", "xy", "xz", "yz")
FINE = ("kxy", "kxz", "yz")


def margin(table, fields):
    indices = ["kxyz".index(f) for f in fields]
    c = Counter(int("".join(r[i] for i in indices), 2) for r in table)
    return tuple(c[i] for i in range(1 << len(fields)))


def verdict(table):
    # The two-key test of ONE-QUESTION.md. Use each occupied row once.
    def connected(points):
        xy = {s[:2] for s in points}
        return xy != {"00", "11"} and xy != {"01", "10"}

    left, right = ({r[1:] for r in table if r[0] == k} for k in "01")
    overlap = left & right
    return bool(left and right and connected(left) and connected(right)), len(overlap), connected(overlap)


def family():
    # Start with every eight-element subset, without assuming the four orbits.
    groups = defaultdict(list)
    for table in combinations(ROWS, 8):
        ok, size, good = verdict(table)
        if ok and size == 2:
            groups[tuple(margin(table, f) for f in FINE)].append(good)
    selected = {m: [] for m, outcomes in groups.items() if set(outcomes) == {True, False}}
    assert len(selected) == 64

    # Reconstruct every multiset consistent with each reported triple.
    by_block = defaultdict(list)
    for b in range(4):
        for n in range(9):
            for t in combinations_with_replacement(ROWS[4*b:4*b+4], n):
                by_block[b, margin(t, "y"), margin(t, "z")].append(t)
    for (kxy, kxz, yz), tables in selected.items():
        choices = [by_block[b, kxy[2*b:2*b+2], kxz[2*b:2*b+2]] for b in range(4)]
        for parts in product(*choices):
            table = sum(parts, ())
            if margin(table, "yz") == yz:
                assert verdict(table)[0]
                tables.append(table)
        assert sum(len(set(t)) == 8 for t in tables) == 2
        assert sum(not verdict(t)[2] for t in tables) == 1
    assert Counter(map(len, selected.values())) == {2: 32, 3: 32}
    return list(selected.values())


def extrema(m):
    assert sorted(m) == [1, 2, 2, 3]
    return divmod(m.index(3), 2), divmod(m.index(1), 2)


def immediate(xy, kz):
    (x0, y0), (xf, _) = extrema(xy)
    (kp, z0), _ = extrema(kz)
    x = 1 - xf
    return f"{1-kp}{x}{y0}{z0 ^ x ^ x0}"  # yes means failure


def delayed(kz, xz):
    (kp, z0), _ = extrema(kz)
    (x, _), (u, _) = extrema(xz)
    return f"{1-kp}{x}0{z0 ^ (x == u)}"  # polarity needs y0


def usable(tables):
    # Record every question together with the answer that means failure.
    return {(r, polarity) for r in ROWS for polarity in (False, True)
            if all(((r in t) == polarity) == (not verdict(t)[2]) for t in tables)}


def main():
    data = family()
    groups = {fs: defaultdict(list) for fs in combinations(PAIRS, 2)}
    total = 0
    for tables in data:
        m = {f: margin(tables[0], f) for f in PAIRS}
        valid = usable(tables)
        for fs, registry in groups.items():
            registry[tuple(m[f] for f in fs)].append(valid)
        for t in tables:
            assert all(margin(t, f) == m[f] for f in PAIRS)
            fails = not verdict(t)[2]
            q = immediate(m["xy"], m["kz"])
            assert (q in t) == fails
            y0 = extrema(m["xy"])[0][1]
            d = delayed(m["kz"], m["xz"])
            assert ((d in t) == (y0 == 0)) == fails
            total += 1
    assert total == 160
    print("64 report triples, 160 completions, both rules passed")
    print("Reports / groups / groups lacking an immediate rule / groups lacking a delayed rule")
    winners, later = [], []
    for fs, registry in groups.items():
        fail = late_fail = 0
        for queries in registry.values():
            fail += not set.intersection(*queries)
            late_fail += not set.intersection(*({r for r, _ in q} for q in queries))
        if not fail:
            winners.append(fs)
        if not late_fail:
            later.append(fs)
        print(*fs, len(registry), fail, late_fail)
        if fs == ("kz", "xz"):
            assert fail == len(registry) == 24
    assert winners == [("kz", "xy")]
    assert later == [("kz", "xy"), ("kz", "xz")]

    # Even keeping the layer and overlap controls, dropping the family
    # promise invalidates the formula. These two have identical reduced data.
    a = "0000 0001 0010 0101 0110 1000 1011 1110".split()
    b = "0000 0001 0010 0101 0110 1000 1010 1111".split()
    assert tuple(a) in sum(data, []) and tuple(b) not in sum(data, [])
    assert all(margin(a, f) == margin(b, f) for f in ("xy", "kz"))
    assert immediate(margin(a, "xy"), margin(a, "kz")) == "1000"
    assert "1000" in a and "1000" in b
    assert verdict(a) == (True, 2, False) and verdict(b) == (True, 2, True)
    print("Removing the family promise breaks the rule even with both overlap sizes equal to two")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
