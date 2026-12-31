# A unique coupling can miss a common line

[Overview](README.md) · [The exact geometric range and one-quarter count](RANGE.md) · [A second example with two possible tables](ONE-QUESTION.md) · [Counting from the reports](COUNTS.md)

**Question.** Take three binary filtrations in the setting of [ULAM.AI, Proposition 2.9](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6). Suppose their three pair laws have exactly one ordinary probability coupling. Does its mass at 111 have to be the normalised dimension of the triple intersection?

No. We can keep the first two subspaces fixed, keep all three pair laws fixed, and change that intersection from zero to a line. The three lines of [Example 6.5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18) are visible inside the second configuration.

The [four-configuration construction](FOUR.md) keeps this example and adds a second independent change.

## 1. Two configurations over any field

Use a basis a,b,c,p,q,r of W = K⁶. A subspace X defines a filtration with value W up through 0, X on (0,1], and zero above 1. Divide dimensions by six. Angled brackets denote linear span.

    A  = ⟨a,p,q⟩       B  = ⟨b,p,r⟩
    C₀ = ⟨c,q,r⟩       C₁ = ⟨c,p,q+r⟩

| Third subspace | A ∩ B | A ∩ C | B ∩ C | A ∩ B ∩ C |
|---|---|---|---|---|
| C₀ | ⟨p⟩ | ⟨q⟩ | ⟨r⟩ | 0 |
| C₁ | ⟨p⟩ | ⟨p⟩ | ⟨p⟩ | ⟨p⟩ |

To check the less obvious entry, a vector of C₁ in A must have zero coefficients on c and r. This leaves only p. Exchange q and r for B. On the plane ⟨q,r⟩ the intersections with A, B and C₁ are precisely ⟨q⟩, ⟨r⟩ and ⟨q+r⟩. This also works over the two-element field.

Each of the three subspaces has dimension 3, each pair meets in dimension 1 and the three spaces span W. Thus every pair law in cell order 00, 01, 10, 11 is **(1,2,2,1)/6** in both configurations. Pair laws retain the dimensions of the intersections. The identities of the lines have been discarded.

**Uniqueness in two steps.** Each pair disagrees with probability 2/3. Summing over the three pairs gives 2, the maximum number of disagreements on one binary triple. Hence neither 000 nor 111 can occur. Every other triple contains exactly one agreeing pair. The six diagonal cells in the three reports now assign mass 1/6 to each of the six remaining triples.

For C₀, picking a basis vector uniformly and recording its membership in A,B,C₀ realizes all of the prescribed intersection dimensions. For C₁, the unique coupling still gives 111 mass zero, whereas representing the triple intersection would require 1/6. No ordinary distribution represents all these upper intersections. Forcing the value at 111 to be 1/6 would give a signed weight of −1/6 at 000. There is no conflict with the pair theorem in §2.

This dimension is minimal for this particular full-pair uniqueness phenomenon with integer dimensions. The [cube argument](MARGINS.md) forces six positive cells. The unique table in dimension units is integral because its occupied cells can be read from edges touching the two zeros. Their mass is at least six.

## 2. A criterion for arbitrary binary subspace filtrations

Write N = dim W > 0, h = dim(A ∩ B ∩ C), c = codim_W(A+B+C), and

    δ = dim((A+B) ∩ C) − dim((A ∩ C) + (B ∩ C)).

This nonnegative dimension measures a failure of distributivity. Use counts in dimension units and divide by N to obtain probabilities. All statements in this section concern these one-step filtrations.

| What must an ordinary distribution represent? | Exact condition |
|---|---|
| All three pair laws | δ ≤ c + h |
| All upper intersections, including the triple | δ ≤ c |

**Proof.** First require the triple mass to equal h. The resulting signed table is forced. Write d_AB = dim(A ∩ B), and use cyclic permutations for the remaining cells.

    T111 = h
    T110 = d_AB − h
    T100 = α_A = dim A − dim((A ∩ B) + (A ∩ C))
    T000 = N − dim A − dim B − dim C + d_AB + d_AC + d_BC − h
         = c − δ.

The first three lines and their cyclic copies are nonnegative. The last equality follows by expanding dim(A+B+C) in two steps. This proves the second row of the criterion. The same expansion gives

    δ = dim A + dim B + dim C − d_AB − d_AC − d_BC + h − dim(A+B+C)
      = α_A − (dim(A+B+C) − dim(B+C)).

Thus δ is symmetric and α_A, α_B, α_C are all at least δ. When only the pairs are prescribed, every table arises by adding s to the four even-parity cells and subtracting s from the four odd ones. In particular T000 + T111 = c + h − δ is fixed, proving necessity in the first row. If c ≥ δ, choose s = 0. Otherwise take s = δ − c. This repairs the negative cell, and the four subtractions are affordable by the bounds on h and the three α values. This proves sufficiency, including for integer counts.

For the three distinct lines in K², (c,h,δ) = (0,0,1), so even pair extension fails. Our configurations give (0,0,0) and (0,1,1). They separate the two tests exactly at the boundary. The criterion concerns numerical laws of intersections. It makes no claim about simultaneous diagonalisation.

## 3. Vary one report, then keep even that report fixed

Take a direct sum of two copies of the six-dimensional example. The first summand always uses C₀. In the second keep A,B fixed, and use the C in the table below. The total dimension is 12. The AB and BC reports are always (2,4,4,2). Only AC can change. Every pair cell is positive throughout.

| Second C | AC counts | Sum of pair disagreements in 12 units | Ordinary integer tables from pairs | Do the triple intersections fit? |
|---|---|---:|---:|---|
| ⟨c,r,q+b⟩ | (1,5,5,1) | 26 | 0 | No |
| C₀ | (2,4,4,2) | 24 | 1 | Yes |
| C₁ | (2,4,4,2) | 24 | 1 | No |
| ⟨c,p,q⟩ | (3,3,3,3) | 22 | 2 | Yes |

The first row exceeds 24. The two middle rows double the unique coupling in §1. In the last row all solutions, in lexicographic order, are

    (t, 2−t, 3−t, 1+t, 2−t, 2+t, 1+t, 1−t),   0 ≤ t ≤ 1.

There are two integer end points and a continuum of real solutions. The prescribed triple dimension one selects t=0. Both integer tables have seven occupied rows. On either domain every path in the restricted sense below has a least support. The middle rows have a unique six-row table where this fails. Compare the [symmetric 0,1,4 experiment](MARGINS.md) in which all three reports change together.

## 4. The same six occupied rows, three questions

Forget multiplicities and use precisely D = {001,010,011,100,101,110}. Change the underlying space in [Definition 3.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8) from the full product to D. We keep both support equations and the path regularity conditions. This is our finite variant. The product result in Proposition 3.4(a) stands.

- **Exact answers.** Each coordinate face retains a connected three-vertex corner. The six rows form a cycle under single-bit changes. Thus every Boolean question, and also every exact answer list, has a least determining coordinate set. See [the criterion](LEAST.md#4-counting-131-without-enumeration).
- **Choosing one answer.** Force option P at 001 and option Q at 010. Allow either elsewhere. The middle bit suffices, and so does the last bit with the roles reversed. Their intersection is empty and no constant choice works.
- **Paths.** Write the bits as kxy. At k=0 the contexts are 01,10,11. At k=1 they are 00,01,10. Each layer is connected by equal x or equal y, but their overlap {01,10} has no such edge.

Let E(S) denote agreement on S. For nonpositive time define N_S(R) = (R ∨ E(S)) ∩ E(Sᶜ), where ∨ is equivalence closure of the union. Let R identify just 001 with 101 beyond equality. Then N_{kx}(R) = N_{ky}(R) = R. In contrast, N_{k}(R) also identifies 010 and 110. With only k fixed, a path can move from 010 to 001, cross to 101 and reach 110. Holding either x or y fixed blocks that extra identification. Use equality for t ≤ −1, R for −1 < t ≤ 0 and the universal relation for t > 0. This is a path with two supports whose intersection fails. Upward closure precludes a least support.

The four exceptional occupied sets of [the three-bit census](LEAST.md#2-the-four-exceptions-on-the-three-bit-cube) are exactly the four possible occupied sets of a unique nonnegative table with twelve positive pair entries. The step from a numerical coupling to its occupied set deliberately forgets weights. We do not assert that a filtration determines the path R.

## Scope and background

The vector-space arguments are written proofs. [Range.lean](Range.lean) covers the integer arithmetic of the block construction in [RANGE.md](RANGE.md). The Lean count theorem in [Margins.lean](Margins.lean) concerns an existing natural-valued table. It does not certify this subspace calculation. Finite-dimensional triples of subspaces have a classical decomposition theory, including the three-line component. For context see [Watatani’s summary of joint work with Enomoto, §1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1935-14.pdf#page=2) on Brenner’s theorem. We claim no priority for that theory or for classical marginal compatibility. The question here came from deciding which conclusions a runtime may draw from a particular report.
