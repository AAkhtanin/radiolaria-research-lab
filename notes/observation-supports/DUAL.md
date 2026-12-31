# Two checks pass. Their only witnesses have disjoint supports.

[Overview](README.md) · [Four geometries](FOUR.md) · [Integer proofs](formal/Dual.lean) · [Finite test](dual_check.py) · [Results](dual-results.txt)

In [Example 6.5 of *Shtukas over Spec ℤ*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18), three distinct lines in a plane give pair laws with no joint distribution. Here each of two tests has a unique answer. Both answers reproduce all three reported pair laws. They can disagree on **every** possible outcome.

## A four-dimensional example over any field

Take a basis p,q,r,s and the three subspaces

    A = span(p,q)     B = span(p,r)     C = span(p,q+r).

The lines in the q,r plane are exactly those in Example 6.5. The p direction is common and the s direction is unused. Write h for the dimension of the common intersection and g for the codimension of the sum. Here h=g=1.

With the binary filtrations of the example, every two-bit table is uniform. Use two tests of an ordinary joint law on the same three bits.

1. Demand all three pair laws and the triple upper intersection, so Pr(111) = h/4 = 1/4.
2. Repeat for the three annihilators in the dual space, then complement all three bits to return to the original labels. This demands the same pair laws and Pr(000) = g/4 = 1/4.

Indeed A° ∩ B° = (A+B)°, whose dimension is the 00 count of AB. Complementing both bits turns the whole dual pair law back into the original law. The common intersection of all three annihilators has dimension g. This reasoning uses only dimensions. It does not assume a common random vector representing the subspaces.

| Law, in units of 1/4 | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Match the original intersection | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Match the annihilator intersection, in original labels | 1 | 0 | 0 | 1 | 0 | 1 | 1 | 0 |

**Why the two checks compete for the same quarter.** Each of the three pairs disagrees with probability 1/2, so the expected number of disagreements is 3/2. A nonconstant binary triple contributes two disagreements and a constant triple contributes zero. Hence Pr(000) + Pr(111) = 1 − (3/2)/2 = 1/4. Either check uses the entire quarter.

Fixing the mass of a single vertex fixes its neighbours by subtraction from their pair cells, and hence the whole cube. The first row lives on odd parity, the second on even parity. Each test alone has one witness. Together they have none. The three pair laws **alone** admit the whole segment between the rows. The [six-dimensional example](FOUR.md) addresses a different question, where the pair laws themselves force a unique distribution.

## The exact distance

Let N>0 be the ambient dimension. Retain h and g and use the defect

    δ = dim((A+B) ∩ C) − dim((A ∩ C) + (B ∩ C)).

Write t=N·Pr(111), u=N·Pr(000). The [rectangle proof](FOUR.md#the-exact-region-for-all-labelled-pair-reports) gives t+u=h+g−δ. Therefore the two tests above require

| Test | t | u | Existence |
|---|---:|---:|---|
| Original | h | g−δ | δ ≤ g |
| Dual, after complementation | h−δ | g | δ ≤ h |

In each row the other six cells are nonnegative whenever the displayed condition holds. This follows from h ≤ U and g ≤ V in the rectangle proof. Both tests pass separately exactly when δ ≤ min(h,g). A single law passes both exactly when δ=0.

**When both tests pass, the total variation distance between their unique laws is 4δ/N.** The difference at 111 is δ/N. The sign of the difference reverses across every edge because both laws have the same pair sums. All eight absolute differences are δ/N. Total variation is half their sum.

The [direct sum decomposition](FOUR.md#why-there-are-no-further-isomorphism-classes) gives N ≥ h+g+2δ. When both checks pass, h and g are each at least δ, so N ≥ 4δ. For positive defect, distance one is attained precisely by direct sums of copies of the four-dimensional example. Equality forces h=g=δ and leaves no coordinate axes beyond the common and unused directions. In particular four dimensions are minimal for two successful but incompatible tests, and disjoint supports require dimension divisible by four.

**Independent count over the two-element field.** In dimension four a discrepancy requires one three-dimensional span, one common line in it and three distinct labelled lines in the two-dimensional quotient. There are 15 choices of the span, 7 choices of the line and 6 orders of the three quotient lines. The product is 630. [Direct enumeration](dual-results.txt) gives 630 disagreements among 300,763 ordered triples of subspaces. Another 215,713 triples pass both tests with equal laws. The other triples fail at least one test. This counts actual ordered triples over a single field. The two quarters count labelled reports.

## If the reports themselves may change

A different question keeps the dimensions of A,B,C and N fixed. We may change the three pair tables, paying the **sum** of their total variation distances from the originals. Keep h and g as the target geometric numbers. Put S=h+g−δ.

| Required of the new pair reports | Minimum cost |
|---|---:|
| Some ordinary coupling | 2 max(0,−S)/N |
| A coupling that matches h | 2 max(0,h−S)/N |
| One coupling that matches h and g | 2δ/N |

Changing a pair's 11 count by m forces changes (m,−m,−m,m) in that report, costing 2|m|/N. Since S rises by the sum of the three signed changes, reaching S′≥0, S′≥h or S′=h+g proves the lower bounds. They apply to real changes as well.

Each bound is attained by changing only AC. In the required number of three-line planes, replace the line of C by the line of A. Each move raises the AC intersection by one, preserves the other two pair reports and h,g, and reduces δ by one. The three required numbers of moves are max(0,−S), max(0,h−S) and δ, each at most δ. No strict positivity constraint is imposed on the edited reports. The [check](repair_check.py) enumerates integer alternatives for 60,171 block profiles through N=10. [Counts by dimension](repair-results.txt) give N, profiles and those without a coupling.

## Proof boundary

[Dual.lean](formal/Dual.lean) checks the integer conditions for separate and simultaneous feasibility, the eight-cell L1 numerator, the sharp bound with equality condition, and the two witness tables in dimension four. It imports the block arithmetic from [RangeBounds](formal/RangeBounds.lean). The annihilator interpretation, real-probability reasoning, isomorphism argument, count over the two-element field and optimal edits are written proofs. The examples are finite variations motivated by the paper. No claim of priority or correction to its product theorem is intended.
