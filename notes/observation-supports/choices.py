"""Least determining field sets for ONE and ALL. Python 3.11+, standard library.
Run python3 -ISB choices.py. No network, project files, models or compilers.

D1 source: radiolaria-radik at 82158b1ccd41e8cf5a15005520dfef6ad29bbd72,
docs/green-m3-preview1/EVIDENCE.md, D1-01. An absent row is distinct from
an admissible row, which always offers at least one acceptable answer.

The published 4,928 count uses a single pair of views, xy and xz, and
requires existence of a ONE rule for each view. The rules can differ.
The least-set counts below test all eight views and then quantify over
all label assignments on each fixed domain. They are separate counts.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Triple xyz is indexed by its binary value, e.g. 001 and 011 are rows 1 and 3.
X, Y, Z = 4, 2, 1
ROWS = range(8)
VIEWS = range(8)
PAIRS = tuple(combinations(VIEWS, 2))
# An input vector assigns 0 absent, 1 {A}, 2 {B}, 3 {A,B} to each row.
A, B, AB = 1, 2, 3


def sufficient(labels, cells):
    """For each nonempty observation cell, test both response contracts."""
    one = all_sets = True
    for cell in cells:
        common, possible = AB, 0
        for r in cell:
            common &= labels[r]
            possible |= labels[r]
        one &= common != 0
        all_sets &= common == possible
    return one, all_sets


def least(views):
    """Intersection of every sufficient view must itself suffice."""
    meet = X | Y | Z
    for view in views:
        meet &= view
    return meet if meet in views else None


def violations(views):
    return {(i, j) for i, j in combinations(views, 2) if i & j not in views}


def groups(domain, view):
    return tuple(tuple(r for r in domain if r & view == value)
                 for value in sorted({r & view for r in domain}))


def views_for(labels, cells):
    one, all_sets = zip(*(sufficient(labels, c) for c in cells))
    return tuple(tuple(v for v in VIEWS if ok[v]) for ok in (one, all_sets))


def one_prediction(domain, i, j):
    # In each shared cell at least one entire view must be constant.
    return all(len({r & i for r in c}) == 1 or len({r & j for r in c}) == 1
               for c in groups(domain, i & j))


def all_prediction(domain, i, j):
    # Within each shared cell, connect by preserving either full view.
    for c in groups(domain, i & j):
        seen = {c[0]}
        while True:
            more = {r for r in c if any((r ^ s) & i == 0 or (r ^ s) & j == 0
                                        for s in seen)}
            if more == seen:
                break
            seen = more
        if len(seen) != len(c):
            return False
    return True


def show_example(title, data, expected):
    domain = tuple(sorted(data))
    cell_sets = tuple(groups(domain, v) for v in VIEWS)
    vo, va = views_for(data, cell_sets)
    assert (least(vo), least(va)) == expected
    assert ((X | Z, X | Y) in violations(vo)) == (expected[0] is None)
    assert ((X | Z, X | Y) in violations(va)) == (expected[1] is None)
    def name(view):
        if view is None:
            return 'no least set'
        return ''.join(c for bit, c in zip((X, Y, Z), 'xyz') if bit & view) or 'empty'
    print(title, ' '.join(f'{r:03b}={["-", "A", "B", "AB"][data[r]]}' for r in domain))
    print('  least ONE:', name(least(vo)), '| least ALL:', name(least(va)))


def run():
    fixed = (X | Z, X | Y)
    labelled, domains, fixed_failures = Counter(), Counter(), Counter()
    checked = 0
    for mask in range(1, 256):
        domain = tuple(r for r in ROWS if mask >> r & 1)
        cells = tuple(groups(domain, v) for v in VIEWS)
        bad_one, bad_all = set(), set()
        for labels in product((A, B, AB), repeat=len(domain)):
            values = dict(zip(domain, labels))
            vo, va = views_for(values, cells)
            assert set(va) <= set(vo)
            o, a = violations(vo), violations(va)
            assert (least(vo) is None) == bool(o)
            assert (least(va) is None) == bool(a)
            labelled[not o, not a] += 1
            fixed_failures[fixed in o, fixed in a] += 1
            bad_one.update(o)
            bad_all.update(a)
        domains[not bad_one, not bad_all] += 1
        for i, j in PAIRS:
            assert ((i, j) not in bad_one) == one_prediction(domain, i, j)
            assert ((i, j) not in bad_all) == all_prediction(domain, i, j)
            checked += 1
        assert (not bad_one) == all((r ^ s).bit_count() <= 1
                                    for r, s in combinations(domain, 2))
    assert checked == 7140
    assert labelled == {(True, True): 51839, (True, False): 1664,
                        (False, True): 10684, (False, False): 1348}
    assert domains == {(True, True): 20, (False, True): 111, (False, False): 124}
    assert fixed_failures == {(True, True): 448, (True, False): 4480,
                              (False, True): 800, (False, False): 59807}
    print('Nonempty domains:', sum(domains.values()))
    print('Nonempty labelled tables:', sum(labelled.values()))
    print('Domain/view-pair checks per contract:', checked)
    print('D1 fixed pair xy,xz -> x, ONE failures:', sum(n for (o, a), n in fixed_failures.items() if o))
    print('Fixed pair xy,xz -> x, ALL failures:', sum(n for (o, a), n in fixed_failures.items() if a))
    print('Existence of a least set across all views by response contract')
    print('                         Both   ONE only   ALL only   Neither')
    for title, counts in [('Labelled tables', labelled), ('All labels on domain', domains)]:
        print(f'{title:22s}{counts[True, True]:7d}{counts[True, False]:11d}'
              f'{counts[False, True]:11d}{counts[False, False]:10d}')
    print('Domains with least ONE for every labelling:', domains[True, True] + domains[True, False])
    print('Domains with least ALL for every labelling:', domains[True, True] + domains[False, True])
    show_example('Full cube:', {r: A if r == 0 else B if r == 3 else AB for r in ROWS},
                 (None, X | Y | Z))
    show_example('Two rows:', {0: A, 3: AB}, (0, None))
    print('PASS')


if __name__ == '__main__':
    run()
