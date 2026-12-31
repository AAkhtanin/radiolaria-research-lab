# Exactly how much of the intersection is missing?

[Opening example](THREE-LINES.md) · [Counting reports](COUNTS.md) · [Lean arithmetic](Range.lean) · [Independent checks](range_check.py) · [Output](range-results.txt)

Fix a field, a positive integer N and three labelled binary pair laws in units of 1/N. Their entries are nonnegative and the one-bit totals agree. Bit 1 always means membership at level 1 in the binary filtration of [Example 6.5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18). We count reports with these labels fixed. The coordinate names, the meanings of 0 and 1, and the dimension N are part of the data.

The [joint region for h and g](FOUR.md) extends these intervals. See the [Lean arithmetic for both coordinates](formal/RangeBounds.lean) and [plane removal](formal/Planes.lean).

## Two intervals read from the same reports

Use dimension units throughout. Write a,b,c for the respective counts of 1 and p,q,r for the 11 counts on AB, AC, BC. Set

    L = max(0, p+q−a, p+r−b, q+r−c)
    U = min(p,q,r)
    S = N−a−b−c+p+q+r.

| Question | Exact range |
|---|---|
| How much mass can an ordinary joint law put on 111, multiplied by N? | All real h in [L, min(U,S)] |
| What can dim(A ∩ B ∩ C) be for subspaces with these pair laws? | All integers h in [L,U] |

An interval with reversed endpoints is empty. In the second row the same A and B can be used throughout. Both intervals follow by elementary dimension counting. The only block we need beyond coordinate axes is **the plane with three distinct lines in Example 6.5**.

### The ordinary table

With h fixed at 111, each remaining cell is forced. The table in dimension units is

| 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| S−h | c−q−r+h | b−p−r+h | r−h | a−p−q+h | q−h | p−h | h |

Nonnegativity is exactly the first interval. Divide by N for probabilities. Integer h selects the integer tables.

### The geometry

The upper bound is inclusion. Inside A the sum of A ∩ B and A ∩ C has dimension p+q−h ≤ a. Cycling the letters proves the lower bound.

For sufficiency choose any integer h in the second interval. Put t = max(0,h−S). In the displayed table add t to 000 and subtract t from each of 100, 010 and 001. Interpret the resulting eight numbers as counts of coordinate axes with the indicated memberships. Adjoin t planes, each carrying the three lines spanned by u, v, u+v for a basis u,v.

Every multiplicity is nonnegative. When t>0 the corrected 100 entry becomes N−b−c+r, the reported BC count at 00. The other two singletons work cyclically. Each plane restores two units of ambient dimension and one unit in each of A,B,C, with zero pair and triple intersections. This constructs the given data over any field, including the two-element field.

Any two ordered pairs of subspaces with the same a,b,p in dimension N are related by an invertible linear map. Extend a basis of the common intersection first inside A and B and then to the ambient space. Transport each construction to the same chosen pair.

### Where the defect goes

For an actual triple write h for its common dimension, g for the codimension of its span and δ for the distributivity defect from [the fixed-triple calculation](THREE-LINES.md#2-a-criterion-for-arbitrary-binary-subspace-filtrations). Then S−h = g−δ. Thus the pair laws extend to an ordinary distribution exactly when δ ≤ g+h. Matching all upper intersections requires δ ≤ g.

For prescribed h the possible defects are exactly the integers

    max(0,h−S) ≤ δ ≤ min(a−p−q+h, b−p−r+h, c−q−r+h).

Necessity follows from g≥0 and the three singleton bounds in the fixed-triple calculation. The same construction works with **any** t in this interval. The defect adds under direct sums, contributing zero per axis and one per plane. This explains why a distribution can match the numerical intersections even in a nondistributive configuration.

## The one-quarter count

Suppose all twelve two-way entries are positive and there is just one ordinary joint law. Its counts are integers since both endpoints are integral. By the [cube argument](MARGINS.md), exactly two opposite cells are empty.

- If 000 and 111 are empty, L=S=0 and U>0. The geometric dimension can be every integer from 0 to U. In particular, a **single** table can leave arbitrarily many dimensions possible as N grows.
- If, for example, 001 and 110 are empty, the first forces h=q+r−c and the second h=p in the table. These bounds coincide, so L=U and geometry has no freedom in h. The other two cases follow by permutation.

Each missing pair leaves six positive labelled cells, with C(N−1,5) assignments summing to N. Each assignment gives distinct reports because the table is unique. **Exactly one quarter** of the 4 C(N−1,5) report triples admit varying h for every N≥6. This counts equally weighted, labelled sets of reports. It says nothing about the frequency of subspaces in a population.

At N=12 the split is 462 out of 1,848. Among the 462, the upper limit U is 1 in 406 cases, 2 in 55 cases and 3 in one case. In general U≥j≥1 occurs in C(N−3j+2,5) cases by reserving j copies of 110,101,011 and one of each singleton. Take a binomial coefficient to be zero when the upper argument is below five.

**An explicit move with A and B fixed.** In the coordinate model for the 000,111 case, take one axis P,Q,R from cells 110,101,011 respectively. Replace the span of Q,R in C by the span of P,Q+R. Each move adds one common dimension. Disjoint triples allow any number of moves up to U. The [six-dimensional example](THREE-LINES.md) makes exactly one move.

## What was checked

[Range.lean](Range.lean) proves the integer block criterion and the two integer ranges, using arithmetic on seven axis multiplicities plus h and a plane count. Its output under [Lean 4.33.1](range-lean-4.33.1.txt) and [Lean 4.37.1](range-lean-4.37.1.txt) lists the standard axioms it uses. The vector-space argument, real interval, defect identity and enumeration formula are written proofs. They are outside those declarations.

[The script](range_check.py) enumerates actual subspaces over the two-element field through ambient dimension four and checks the explicit six- and twelve-dimensional constructions. Separately it enumerates axis and plane counts and every consistent triple of integer margins for N=1 through 12. These are different checks. At N=12 the second check covers 63,553 consistent triples including zeros. It does not enumerate all triples of subspaces in dimension twelve.

For background on the classical decomposition of three subspaces see [Watatani on Brenner’s theorem](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1935-14.pdf#page=2). The construction above is self-contained. We make no priority claim.
