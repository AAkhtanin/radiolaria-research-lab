# One joint law, four geometries

[One-page introduction](Four-geometries.pdf) · [Worked pair laws](THREE-LINES.md) · [Earlier interval argument](RANGE.md) · [Exact counts](CENSUS.md) · [Lean scope](formal/README.md)

In [ULAM.AI, Example 6.5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18), three distinct lines in a plane give pair laws with no ordinary coupling. We use that plane twice, on disjoint coordinates. The resulting reports determine every probability in a joint distribution. They still allow four different configurations of three labelled subspaces, even with the first two subspaces fixed.

[A complementary test in four dimensions](DUAL.md) uses a common line and one unused dimension. It shows how two valid numerical checks can require disjoint laws.

## Four choices in dimension six

Take a basis a,b,c,p,q,r over any field. Fix A = ⟨a,p,q⟩ and B = ⟨b,p,r⟩. Set h = dim(A ∩ B ∩ C) and g = codim(A+B+C) in the six-dimensional ambient space. Choose C from this square.

| | g = 0, the sum fills the space | g = 1, the sum misses one dimension |
|---|---|---|
| h = 0, no common line | ⟨c,q,r⟩ | ⟨a+b,q,r⟩ |
| h = 1, a common line | ⟨c,p,q+r⟩ | ⟨a+b,p,q+r⟩ |

Moving right replaces c by a+b. In the a,b plane the three lines are ⟨a⟩, ⟨b⟩, ⟨a+b⟩. The c direction becomes unused. Moving down replaces q,r in C by p,q+r. The q,r plane carries the three lines, and p becomes common. Each move works over the field of two elements. They commute.

All three spaces have dimension three. Each pair meets in dimension one. With bit 1 denoting membership, every pair law in order 00,01,10,11 is (1,2,2,1)/6. The expected number of disagreeing pairs is two, the maximum on any binary triple. Thus 000 and 111 have zero mass. Each other cell is fixed by its sole agreeing pair and has mass 1/6.

**Even after we reveal the dimension of every intersection, we can still move horizontally.** In particular the two top entries have identical numerical intersection data, including h = 0. The left one has a common coordinate basis. The right one contains a three-line plane and has no such basis. For a common coordinate basis the counts at 111 and 000 would be h and g. The unique ordinary table forces both to vanish.

## The exact region for all labelled pair reports

Let N be a positive integer. The three binary pair tables have nonnegative integer entries summing to N in each table and consistent one-bit counts. Write a,b,c for the counts of ones and p,q,r for the 11 entries on AB,AC,BC. Here the letters denote counts. Define

    U = min(p,q,r)
    V = min(N−a−b+p, N−a−c+q, N−b−c+r)
    S = N−a−b−c+p+q+r.

The three numbers in the minimum defining V are the reported 00 entries. For any ordinary table in count units, T111 + T000 = S.

**Claim.** The isomorphism classes of triples over a fixed field realising these reports are indexed by exactly the integer points

    0 ≤ h ≤ U,       0 ≤ g ≤ V,       h + g ≥ S.

The number of three-line planes is δ = h+g−S. Two triples are identified if a single invertible linear map carries each labelled subspace to its counterpart. With A and B prescribed and of the specified dimensions and intersection, the equivalence is under their simultaneous setwise stabiliser.

**Ordinary distributions.** In the same plot use coordinates (t,u) = (N·Pr(111), N·Pr(000)). They occupy the real segment t+u=S in the rectangle. Its integral points give integer tables. Here t,u are probability data. They need not equal the h,g of a particular configuration. The segment is nonempty exactly when 0 ≤ S ≤ U+V. Geometry is possible exactly when S ≤ U+V.

### Construction and necessity

A coordinate axis labelled by three bits belongs to the indicated subspaces. A plane has the three distinct lines of Example 6.5. Take a direct sum with the following multiplicities.

| Type | Number |
|---|---:|
| 111 and 000 | h and g |
| 110, 101, 011 | p−h, q−h, r−h |
| 100, 010, 001 | N−b−c+r−g, N−a−c+q−g, N−a−b+p−g |
| Three-line plane | h+g−S |

The inequalities give exactly nonnegativity. Each plane contributes two dimensions and one dimension to each space. Summing recovers the six input counts and N. A choice of adapted bases carries the ordered pair A,B to any other pair with the same dimensions and intersection. This transports every construction to the same A,B.

Conversely, h is bounded by each pair intersection and g by each pair sum's codimension. Expanding the dimension of the sum gives

    h + g − S = dim((A+B) ∩ C) − dim((A ∩ C) + (B ∩ C)) ≥ 0.

Setting the plane count to zero recovers the ordinary table, including its six remaining entries. The same addition and subtraction work for real weights, proving the segment statement. The [integer calculation](formal/RangeBounds.lean) is in Lean. The geometric interpretation is proved here.

### Why there are no further isomorphism classes

This is the classical three-subspace decomposition. See [Watatani's account of Brenner's theorem, §1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1935-14.pdf#page=2) for background. Here is the finite-dimensional argument over an arbitrary field.

1. Split the common intersection H off each pair intersection. The three resulting complements P,Q,R, together with H, form a direct sum M. For example any P component in a vanishing sum lies in C as the other three terms do, hence is zero by the choice of P. Apply the same argument cyclically.
2. Modulo M the three images A′,B′,C′ have pairwise zero intersections. Indeed M is the sum of its parts in any chosen two spaces, so any equality modulo M between them lifts to an actual common vector after subtraction of those parts.
3. Take a basis of C′ ∩ (A′+B′). Write each basis vector uniquely as uᵢ + vᵢ with uᵢ in A′ and vᵢ in B′. Both lists are independent because the pair intersections vanish. Lift each sum to C. Since M lies in A+B, split that lift in A+B, giving lifts of uᵢ and vᵢ with exactly the chosen sum.
4. These pairs of lifts give independent planes. Extend the two projected lists to bases of A′ and B′, and extend the projected sums to a basis of C′. The added C′ directions are independent modulo A′+B′. Lift the added directions inside their spaces. Append a basis of M adapted to step 1 and complete the ambient basis.

In this basis all the remaining directions are coordinate axes. Every plane contributes one to the displayed defect, every axis contributes zero. The multiplicities are thus forced by the reports and (h,g). Matching the bases proves sufficiency for isomorphism. Distinct pairs (h,g) cannot be isomorphic.

## Two quarters, with different denominators

Assume henceforth that **all twelve pair entries are strictly positive**, the labels are fixed and each report triple is counted once. Four opposite pairs of cube vertices give four signed sums z. Each is the sum of the two corresponding entries of any signed completion. The four values are S and the three numbers 00ᵢ + 11ᵢ − S for the three pair reports i. They depend only on the input. Any two sum to two strictly positive pair cells, so at most one can be nonpositive. The [alternating-change argument](COUNTS.md) gives uniqueness exactly at minimum z = 0 and impossibility exactly at minimum z < 0.

**Unique coupling.** When the unique exceptional pair is 000,111, S = 0. All (U+1)(V+1) geometric choices occur, while the coupling uses only (0,0). For each other orientation its signed sum is zero, so S equals the sum of one pair's 00 and 11 entries, hence S ≥ U+V. Feasibility forces equality. Only the corner (U,V) is possible. Each orientation has C(N−1,5) labelled reports, as proved in [RANGE](RANGE.md). Thus for N≥6 exactly one quarter allow both h and g to vary independently.

**No coupling.** If S = −j < 0, the full rectangle is feasible, with δ = h+g+j. If another signed sum is negative, S exceeds that pair's 00+11 and exceeds U+V. No subspaces can realise these reports. Flipping bit labels permutes the four exceptional orientations bijectively for counting. Such flips need not preserve the subspace interpretation. Exactly one quarter of the impossible positive reports are geometric whenever this class is nonempty (N≥8).

### Removing the forced planes

At S = −j every realisation contains at least j three-line summands in the decomposition. Removing j copies keeps h,g and all 00 and 11 entries fixed. It subtracts j from each 01 and 10 entry in every report and reduces N by 2j. The resulting S is zero. All six axis counts at h=g=0 are the original positive 11 and 00 counts, so the reduced reports stay strictly positive. Conversely adding j copies recovers the original reports. The minimum j is attained at h=g=0. This identifies the exact contribution of Example 6.5 to the failure.

In dimension units the minimum number of summands to remove equals the excess of the total pair disagreements over 2N, divided by two. This statement concerns removal of these plane summands. No optimisation over arbitrary edits is implied. [Lean arithmetic for the shift](formal/Planes.lean) · [Counting proof and independent computation](CENSUS.md).

At N=12 there are 1,848 positive reports with a unique ordinary law. Of these, 462 admit the whole rectangle. Of the 592 positive reports with no ordinary law, 148 come from subspaces. The two groups of reports are disjoint. These are exact combinatorial frequencies, with no sampling law on triples of subspaces and no priority claim.
