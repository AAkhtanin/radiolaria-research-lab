"""Reproduce the finite checks in ONE-QUESTION.md with Python 3.11 or later."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

WORDS = tuple(product((0, 1), repeat=4))  # k, x, y, z
TARGET = ((2, 1, 1, 1, 1, 1, 0, 1), (2, 1, 1, 1, 1, 1, 1, 0), (2, 2, 3, 1))


def margins(rows):
    kxy, kxz, yz, xz = [0] * 8, [0] * 8, [0] * 4, [0] * 4
    for k, x, y, z in rows:
        kxy[4*k + 2*x + y] += 1
        kxz[4*k + 2*x + z] += 1
        yz[2*y + z] += 1
        xz[2*x + z] += 1
    return tuple(kxy), tuple(kxz), tuple(yz), tuple(xz)


def connected(contexts):
    # In a binary square, only two opposite corners are disconnected.
    points = {(x, y) for x, y, z in contexts}
    return points not in ({(0, 0), (1, 1)}, {(1, 0), (0, 1)})


def census():
    full, weak, strong = defaultdict(list), defaultdict(list), defaultdict(list)
    for n in range(1, 17):
        for rows in combinations(WORDS, n):
            kxy, kxz, yz, xz = margins(rows)
            key = (kxy, kxz, yz)
            full[key].append(rows)
            a, b = set(), set()
            for k, x, y, z in rows:
                (a, b)[k].add((x, y, z))
            if len(a & b) == 2 and connected(a) and connected(b):
                item = (rows, connected(a & b))
                weak[kxy, xz, yz].append(item)
                strong[key].append(item)

    summaries = Counter()
    for label, groups, expected in (("kxy xz yz", weak, 256), ("kxy kxz yz", strong, 64)):
        sizes = Counter()
        for key, group in groups.items():
            for (u, a), (v, b) in combinations(group, 2):
                if a == b:
                    continue
                # Matching by kxy makes this difference count the changed z bits.
                sizes[len(u), len(set(u) - set(v))] += 1
                if groups is strong:
                    assert len(full[key]) == 2  # without the overlap controls
                    multisets = list(with_repetitions(key))
                    good, bad = [], []
                    for rows in multisets:
                        left, right = ({row[1:] for row in rows if row[0] == k} for k in (0, 1))
                        assert connected(left) and connected(right)
                        (good if connected(left & right) else bad).append(set(rows))
                    # Count all row membership bits constant on each answer class and
                    # opposite across the two classes, in either orientation.
                    bits = ((set.intersection(*bad) - set.union(*good)) |
                            (set.intersection(*good) - set.union(*bad)))
                    summaries[len(bad), len(good), len(bits)] += 1
        assert sizes == {(8, 4): expected}
        print(label, "=>", expected, "pairs, each with 8 rows and 4 changed z bits")
    assert summaries == {(1, 1, 8): 32, (1, 2, 4): 32}
    print("Allowing repetitions, (fail, pass, separating row queries)", sorted(summaries.items()))
    return full[TARGET]


def with_repetitions(key=TARGET):
    # The kx block sizes are fixed by the target. Enumerate unordered multisets.
    blocks = [combinations_with_replacement(WORDS[4*i:4*i+4], n)
              for i, n in enumerate(sum(key[0][j:j+2]) for j in range(0, 8, 2))]
    for parts in product(*blocks):
        rows = sum(parts, ())
        if margins(rows)[:3] == key:
            yield rows


def partitions(n):
    # Restricted growth strings enumerate all equivalences exactly once.
    if n == 1:
        yield (0,)
        return
    for part in partitions(n - 1):
        for value in range(max(part) + 2):
            yield part + (value,)


def relation(labels):
    return frozenset((i, j) for i, a in enumerate(labels)
                     for j, b in enumerate(labels) if a == b)


def join(p, q):
    links = set(p | q)
    while True:
        more = {(i, j) for i, k in links for l, j in links if k == l}
        if more <= links:
            return links
        links |= more


def direct_check(rows):
    # Calculate the two support equations directly, without the graph criterion.
    def equal(*fields):
        return relation([tuple(r[i] for i in fields) for r in rows])

    i, j, k = equal(0, 1), equal(0, 2), equal(0)
    ic, jc, kc = equal(2, 3), equal(1, 3), equal(1, 2, 3)
    assert join(i, j) == k
    total = failures = 0
    for labels in partitions(len(rows)):
        total += 1
        r = relation(labels)
        if not (r <= ic and r <= jc):
            continue  # necessary for the two premises
        if (join(r, i) & ic) == r and (join(r, j) & jc) == r:
            failures += (join(r, k) & kc) != r
    assert total == {7: 877, 8: 4140}[len(rows)]
    return failures


def display(rows):
    return " ".join("".join(map(str, r)) for r in rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are active.")
    distinct = census()
    multisets = set(with_repetitions())
    assert len(multisets) == 3 and set(distinct) <= multisets
    extra = multisets - set(distinct)
    assert len(distinct) == 2 and len(extra) == 1
    for rows in reversed(distinct):
        failures = direct_check(rows)
        bit = int((0, 1, 0, 0) in rows)
        assert failures == (0 if bit else 2)
        print(display(rows), "=> 0100 present =", bit, "| failures among 4140 partitions =", failures)
    more = extra.pop()
    assert direct_check(tuple(sorted(set(more)))) == 0
    assert (0,1,0,0) not in more
    for rows in multisets:
        assert ((1,0,0,0) in rows) == (direct_check(tuple(sorted(set(rows)))) > 0)
    print(display(more), "=> additional completion, 0 failures among 877 partitions of its 7 distinct rows")
    print("1000 occurs iff transfer fails in the three completions")
    print("PASS")
