# How many tables do the three reports allow?

[Overview](README.md) · [Cube proof and original checks](MARGINS.md) · [Subspaces](THREE-LINES.md)

A reader receives only three nonnegative integer margins AB, BC, AC of total N. First verify that their three shared one-bit marginals agree. If any fails there is no joint table. Otherwise the following count includes infeasible inputs. We count tables on the eight labelled cells of a binary cube. There are no extra structural zeros, ordering constraints or common occurrence identifiers.

## A formula in sixteen numbers

Take all twelve entries of the three reports. Append four numbers, one per unordered pair of antipodes {u,ū}. To obtain one of them, flip coordinate i throughout the reports if uᵢ is one. Count disagreements d in each recoded pair and put

    z[u] = N − (d_AB + d_BC + d_AC)/2.

Let m be the minimum of the resulting sixteen numbers. Then

    number of nonnegative integer tables = max(0, 1 + m).

For real weights the sign of m gives an empty interval, a single point or an interval of positive length. With strictly positive input entries, a unique table forces precisely one antipodal pair to be absent. The zero z[u] tells the reader which one.

**Proof.** A signed integer table always exists after the one-bit check. Set T111=0. Use each reported 11 count for the cell where exactly that pair is one. Derive the three single-one cells by subtraction from the one-bit totals. Set T000 from N. Each pair is then correct because its total, both one-bit margins and its 11 entry fix all four entries.

Any solution changes T by adding t on the even vertices and subtracting t on the odd vertices. The changes must alternate on every edge and the cube is connected. The interval for t is [−min_even T, min_odd T]. Its signed width is the smallest sum of one even and one odd vertex. Of the sixteen such pairs, twelve are edges, exactly the reported entries. The other four are antipodes. Every nonconstant triple contributes two pair disagreements and every constant triple contributes none. Thus the antipodal sum is z[u], also for signed tables. Integer endpoints give the count. With positive entries no two adjacent vertices may be empty. Zeros of opposite parity must therefore be antipodal, and every remaining vertex neighbours one of them.

The classical interval and cycle-inequality background is in [Wainwright and Jordan, Example 8.7, pp. 231–233](https://www.cs.columbia.edu/~blei/fogm/2023F/readings/WainwrightJordan2008.pdf#page=232). We use this elementary cube calculation to connect the equality case to [four failures of least path support](LEAST.md#2-the-four-exceptions-on-the-three-bit-cube).

## What stays determined even when the table does not

| Each of the three reports | Pair disagreements, summed | z[000] | Integer tables |
|---|---:|---:|---:|
| (1,5,5,1) | 30 | −3 | 0 |
| (2,4,4,2) | 24 | 0 | 1 |
| (3,3,3,3) | 18 | 3 | 4 |

The middle row forces two copies of each nonconstant triple. The last row has exactly **nine nonconstant observations in every solution**. Their number is fixed even though the table is ambiguous. Two solutions have all eight vertices occupied. The two extreme solutions occupy just one parity class. On the latter, knowing the first and last bits determines the middle bit by parity, as does knowing the first and middle. The first bit alone does not. Thus the same reports settle one aggregate and leave the universal support guarantee undecided.

When at least two tables are possible, a linear question with cell weights w is determined precisely when the sum of its even coefficients equals the sum of its odd coefficients. This follows by pairing w with the alternating change vector. For a threshold of a linear quantity one can test the two endpoints. A nonlinear question may need the interior as well. For example, here the endpoints agree that the table lacks full occupancy, while the two interior solutions have full occupancy.

## Counting all margins of a given solution multiplicity

For strictly positive pair entries, the number of margin triples of total N that specify a unique table is 4·C(N−1,5) for N≥6, zero below. Pick the two absent antipodes and distribute N positively on the six remaining cells. Each table determines its own margins uniquely and conversely on this class.

For q=m+1≥2 solutions let n=N−4m. If n<0 the count is zero. Otherwise the number of distinct triples of margins with q solutions is

    C(n+7,7) − 2 C(n+3,7) + C(n−1,7),

where an upper index below 7 contributes zero. Take the endpoint with minimum even entry zero and minimum odd entry m. Subtract m from every odd entry. This gives a table of mass n with a zero on each side. Conversely, adding m at every odd vertex restores such an endpoint and makes all edge sums positive. This is a bijection since the chosen endpoint is unique. Count compositions and exclude those strictly positive on one or both parity classes.

At mass 12 this gives 1,848, 5,776, 328 and 1 margin triples for q=1,2,3,4 respectively. Those are 7,953 different triples accounting for 14,388 tables with positive pair counts. The [archived census](bridge-results.txt) begins with all 50,388 tables, including those with zero pair counts. The totals have different denominators.

**Including impossible reports.** For strictly positive, consistent margins at most one antipodal sum can be nonpositive. Two such sums add up to two positive edge sums, by pairing the even member of each with the odd member of the other. Recode that exceptional pair as 000 and 111 and call its sum −j with j≥0. The signed solution with T111=0 has T000=−j. Its three neighbours must each carry at least j+1 and the neighbours of 111 at least one. Those bounds make every edge positive. There are N−2j−6 units left to distribute freely among these six cells. Including the four choices of antipodes gives 4 C(N−2j−1,5) sets of reports. At N=12 the impossible cases number 504+84+4=592. Together with the feasible ones there are 8,545 consistent, strictly positive triples. [Exact checks](range-results.txt).

## An extension in dimension

For n≥3 binary coordinates, suppose **all n reports obtained by dropping one coordinate** have strictly positive entries and some nonnegative table realizes them. These are (n−1)-way reports. Every edge sum is known. The alternating-change proof still gives uniqueness precisely when there is an empty vertex of each parity. Any such two holes differ on at least three coordinates because edge sums are positive.

Choose two differing coordinates x,y and let k be the remaining tuple. By relabelling, the two holes are (a,00) and (b,11) with a≠b. All four neighbours (a,01),(a,10),(b,01),(b,10) are occupied. Identify just (a,01) with (b,01) beyond equality. The two tests at fixed kx and ky leave this relation unchanged because neither 00 nor 11 is shared by those keys. The k test adds the link at 10. The same step path as in [the six-row example](THREE-LINES.md) has no least support.

Thus uniqueness forces a failure for some path in every such dimension. The converse from the three-bit exceptional family does not extend. In four bits remove 0000 and 1111 and put one unit elsewhere. All faces are connected when nonempty, the same path obstruction applies, yet both holes are even. Adding one to each even cell and subtracting one from each odd cell gives another nonnegative solution.

### A distance test for arbitrary dimension

Keep the full (n−1)-coordinate projections, now for any n≥2. A hole is a missing vertex. No two holes are adjacent.

| Universal guarantee on the occupied set | Exact condition |
|---|---|
| Every Boolean question has a least determining set | Any two holes differ in at least three positions |
| Every admissible path has a least support | At most one hole |
| Every key partition can be recovered for every view | At most one hole |

Two holes at distance two leave only a disconnected diagonal in a square face. The two one-coordinate refinements of that face's key cannot transfer even for Boolean answers. Conversely, holes at pairwise distance at least three leave every nonempty face connected. On a shortest cube walk between two present vertices of that face, replace each two-step segment through a hole by the other side of the square. The alternative corner has distance two from the hole and must be present. These walks give all the required layer connections in [the finite test](LEAST.md).

Two holes at greater distance give the two-link obstruction above, whatever their parities. With one hole we can reset toward its antipode. With none we can reset toward any vertex. The [reset proof](CHAINS.md) gives recovery and hence path transfer. The converse for recovery follows by the same implication.

In four bits 743 domains have all three-coordinate projections full. Of them 57 pass the Boolean test, 17 the path test. Among the 40 domains separating the two guarantees, 32 have unique count recovery and 8 do not. [Graph checks](faces_check.py) · [Results](faces-results.txt). These counts refer to occupied sets, independent of positive multiplicities.

These derivations are written extensions. Margins.lean formalises the natural-count uniqueness statement on three bits. The higher-dimensional statements use the arguments here.
