# Counting what the pair reports leave open

[Four geometries](FOUR.md) · [Script](census.mjs) · [Transcript](census-results.txt) · [Full pair-count argument](COUNTS.md)

All reports are labelled AB, AC, BC. Each has integer counts of total N with consistent shared one-bit counts. C(n,k) denotes a binomial coefficient, taken to be zero for n < k. Repeated reports count once. A labelled report triple is different from a choice of subspaces and from an eight-cell table.

## Fixed orientation, all N

Suppose all pair entries are positive. At S = −j, j ≥ 0, use the three 11 counts and the three 00 counts as six positive integers. They sum to N−2j. They determine the full reports by the coordinate construction at h=g=0 and j planes. Each pair's off-diagonals are positive sums of two axis counts and j. Conversely every such composition works. There are C(N−2j−1,5) reports in this orientation. Flipping bit labels gives the other three orientations, disjoint because two nonpositive antipodal sums are impossible here.

| N = 12, minimum signed antipodal sum | All orientations | Exceptional pair 000,111 | Geometric consequence |
|---|---:|---:|---|
| 0 | 1,848 | 462 | Exactly these 462 allow h and g to vary. All 1,848 are geometric. |
| −1 | 504 | 126 | Exactly these 126 are geometric. At least one plane is forced. |
| −2 | 84 | 21 | Exactly these 21 are geometric. At least two planes are forced. |
| −3 | 4 | 1 | Exactly this one is geometric. At least three planes are forced. |

At N = 12 there are 63,553 compatible one-bit report triples, 8,545 with all pair entries positive. The other 6,105 positive triples outside the four rows have multiple ordinary completions in integer units. The last three rows give 148 of 592. Each is obtained by adding j three-line planes to the corresponding zero-layer configuration at dimension 12−2j.

## How many configurations have identical reports?

On the S=0 layer U and V are the minima of the two groups of three axis counts. For i,k ≥ 1, reserving i copies of each doubleton and k of each singleton gives

    # {U ≥ i, V ≥ k} = C(N−3i−3k+5, 5).

At N=12 the exact distribution is

| U by V | V=1 | V=2 | V=3 |
|---|---:|---:|---:|
| U=1 | 351 | 54 | 1 |
| U=2 | 54 | 1 | 0 |
| U=3 | 1 | 0 | 0 |

Adding over the grid gives 462 reports. Weighting each by (U+1)(V+1) gives **2,077 isomorphism classes** across these reports. A single report triple supports as many as nine classes at this N. It has all pair tables (2,4,4,2). The [classification](FOUR.md) is used in interpreting this weighted count.

## What changes when zeros are allowed?

The first quarter requires strictly positive pair entries. Here is the replacement without that assumption. For an ordinary table H in integer units, its even cells are 000,011,101,110 and its odd cells are 111,100,010,001. Changes preserving all pair reports are precisely the alternating changes. At the endpoint with the smallest possible 111 count one odd cell is zero. The ordinary width w is the minimum of all four even cells. There are w+1 integer tables. For geometry, the largest possible h can go further. Relative to this endpoint the geometric width is the minimum of just the three doubletons. See the [two intervals](RANGE.md).

For j ≥ 1, the number of reports with w+1 ordinary integer tables and at least j additional geometric heights is

    C(N−4w−3j+6,6) − C(N−4w−3j+2,6).

Indeed 000 must be exactly w, all three doubletons must be at least w+j, and the minimum odd cell must be zero. After reserving the lower bounds, seven cells are free. Subtract allocations with every odd cell positive. The canonical endpoint is unique, so we counted reports. At w=0, j=1 this gives C(N+3,6) − C(N−1,6).

An arbitrary unique ordinary table has a zero of each parity. Inclusion-exclusion gives C(N+7,7) − 2 C(N+3,7) + C(N−1,7) such tables. With N=12 and zeros allowed, **4,543 of 37,848** unique reports allow varying h. At N=3 the single example is the three doubletons. This explains why six is the minimum only under the strict positivity condition.

The second quarter for negative sums persists even with zero entries. Two negative sums cannot coexist because their sum is nonnegative. At S=−j<0 allow six nonnegative axis counts of total N−2j, giving C(N−2j+5,5) geometric reports. The other three orientations have the same cardinality and admit no subspace triple.

## Checks

Run `node census.mjs` using Node 18 or later. The program compares the count identities with enumeration by one-bit totals and all consistent pair intersections for N=1 through 18. Its last four lines before PASS use actual binary vector spaces for the four six-dimensional constructions. The enumeration relies on the proved bounds for the general geometric verdict. It does not enumerate all subspaces in dimension 18. The earlier [finite-field check](range-results.txt) and [independent enumeration](range_check.py) have a different scope. The all-N counting arguments here are written proofs.
