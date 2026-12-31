# Intersection of two supports on a finite relation

[Least supports and four exceptions](LEAST.md) · [Worked example](README.md) · [Original §3](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=7) · [Source TeX](https://www.ulam.ai/archive/shtukas-over-spec-z.tex)

We take the two equations in ULAM.AI, *Shtukas over Spec ℤ*, Definition 3.2 (15 December 2026), and change the domain. The statement below concerns the **intersection step** in Proposition 3.4(a). It says nothing about entropy, the norm, or an arithmetic object.

**Formal proof.** [UF.pair_iff](formal/lean/UF_Result.lean) proves the two-view criterion including the residual fields outside both views. [UF.least_iff](formal/README.md) proves the global reduction.

## 1. Definitions and statement

Let D be a finite nonempty set of distinct triples (k,x,y). Write Dₐ for the set of contexts (x,y) at key a, using only keys present in D. Let I = {k,x}, J = {k,y}, K = {k}. Fix this pair of supports throughout. All equivalences are on D, ordered by inclusion. E(L) means equality of the fields in L. Write ∨ for equivalence closure of a union and ∧ for intersection. Write Lᶜ for the complement in the three fields. Define

    N_L(R) = (R ∨ E(L)) ∧ E(Lᶜ).

A path p from real times to equivalences is increasing in the weak sense, has finite range, is constant on some interval (t−ε,t] at each t, and attains both the diagonal and the universal relation. A field set L supports p if

- p(t) contains E(L) for t > 0, and
- N_L(p(t)) = p(t) for t ≤ 0.

Terms such as positive and nonpositive refer to the parameter t. Within a set of contexts, connect two vertices if their x values agree or their y values agree. The **key graph** G has an edge ab for each nonempty overlap Hₐᵦ = Dₐ ∩ Dᵦ. For a fixed x-value u, let Gˣ(u) consist of the edges whose overlap contains some (u,y). Define Gʸ(v) similarly. A cycle is induced if no two nonconsecutive vertices on it are adjacent. Triangles are included.

**Criterion.** Every path supported by I and J on D is supported by K if and only if all three statements hold.

1. Each Dₐ is connected.
2. Every nonempty Hₐᵦ is connected.
3. Every induced cycle of G lies entirely in some Gˣ(u) or entirely in some Gʸ(v). The chosen value can depend on the cycle. The contexts witnessing that value may vary from edge to edge.

Condition 1 is equivalent to the positive-time implication. Conditions 2 and 3 together are equivalent to the nonpositive implication for every equivalence R. In particular, neither sign can be omitted.

To pass between relations and paths, a nonpositive-time failure at R gives a path taking the diagonal up to and including −1, then R through 0, then the universal relation. A positive-side failure at S gives the diagonal through 0, S on (0,1], then the universal relation. Both are increasing and locally constant on the left. The diagonal is fixed by each N_L since rows are distinct. These constructions prove necessity for paths, and the pointwise implications give sufficiency.

## 2. Positive time and Boolean decisions

For any two views on a finite table, E(I) ∨ E(J) is contained in E(K). The join relates exactly the rows connected by steps preserving I or J. Here each such component lies inside one key fibre, so equality holds exactly under condition 1. Equality gives the implication at positive time. If equality fails, take S to be the join itself.

This is also a statement about decisions. Say that L determines f when f is constant on E(L) classes. If the join is E(K), every Boolean f determined by both I and J is determined by K, by constancy along paths. If the join is smaller, the indicator of a component of a disconnected K-fibre is a counterexample. A particular f may still be constant on every K-fibre. The quantifier over f matters.

On a full product, one can splice two agreeing rows to connect them. On a restriction there may be a longer path, or no path at all. This component argument is related to familiar support-connectivity arguments, for example [Peters on the intersection property](https://arxiv.org/abs/1403.0408). The nonpositive-time implication below is a different assertion about equivalence relations.

## 3. Nonpositive time

Assume N_I(R) = N_J(R) = R. Then R preserves both y and x, hence it relates only rows with the same context. For each edge ab, call a context in its overlap marked if the two rows at that context are R-related.

**Local propagation.** If one context (u,v) is marked and (u,w) belongs to the same overlap, move within key a at fixed x = u, cross using R, then move within b at the same x. The endpoints agree on y = w. The I equation marks (u,w). The J equation does the same for equal y. Under condition 2, an edge is therefore either entirely marked or entirely unmarked.

**What the three joins see.** In R ∨ E(I), a path stays at one fixed x. Within each key all rows at that x can be exchanged. It can cross from key to key precisely along marked edges in Gˣ(x). Conversely, any such path of keys can be lifted to rows by choosing a shared context on each of its edges at that x. Meeting with E(Iᶜ) requires the endpoints also to have equal y. Thus if a marked path in this slice has endpoints joined by an edge in the same slice, that edge is marked. The J equation gives the corresponding statement for y. For K, within-key moves are unrestricted. Consequently the K equation says exactly that every edge of G whose endpoints are linked by a marked path is marked. For equal keys and equal contexts the endpoints are the same row.

**Sufficiency.** Suppose the K equation fails. Choose an unmarked edge with a shortest possible marked path between its endpoints, minimizing over all such edges. Length one is impossible because the path edge would already be marked. For length two the resulting cycle is a triangle. For any greater length, a marked chord would shorten the path and an unmarked chord would yield a shorter counterexample. The cycle is therefore induced. By condition 3 the whole cycle lies in a single x or y slice. Local propagation through that slice forces the missing edge, a contradiction.

**Necessity of condition 2.** If Hₐᵦ is disconnected, relate a to b at exactly the contexts of one component. All remaining classes are singletons. Within any single x or y slice, every common context reached from a marked one is in that component. No other key can be reached. Both premises hold. The K join connects the two entire fibres and identifies the rows over every other common context as well.

**Necessity of condition 3.** Take an induced cycle not contained in any single slice. Omit one edge and relate adjacent keys along the remaining path at all their shared contexts. Include both directions and the diagonal. This is already an equivalence. Two consecutive marked edges sharing a context would give either a chord or, for a triangle, a common context for the whole cycle, both impossible.

Within a fixed x or y, any new identification would have to connect path vertices that share a context. Among nonconsecutive path vertices only the endpoints can be adjacent in G. To add their pair in a fixed slice one would need every path edge and the omitted edge in that slice. This contradicts the choice of cycle. Hence both premises hold, but the K operation connects the two ends and identifies them at the omitted overlap. This proves the criterion.

The older sufficient hypothesis follows at once. If G is chordal and every triangle has a context common to all three vertices, condition 3 holds. Conversely, a chordless square can satisfy it. For i modulo 4 put Dᵢ = {(0,i), (0,i+1), (1,i)} with addition modulo 4. All overlaps on the cycle contain x = 0. For a failing square use {00,01}, {00,10}, {10,11}, {11,01} in that order. Both squares have connected fibres and singleton edge overlaps.

## 4. From six rows to a one-bit edit

**Two keys.** With no cycle, condition 2 is exact for nonpositive time. Set D₀ = {00,01,11}, D₁ = {00,10,11}. Each fibre is connected, their overlap {00,11} is disconnected. Relating just 000 and 100 passes I and J. N_K adds 011 ~ 111. Adding row 101 connects the overlap and removes this obstruction for every R.

**Three keys.** Set D₀ = {00,01}, D₁ = {00,10,11}, D₂ = {01,11}. Each pair shares one context. For the nonsingleton classes {000,100} and {111,211}, the K join links through key 1 and adds 001 ~ 201. The two selected contexts at key 1 differ on both axes, so neither local equation forces this pair. The triangle uses 00, 11 and 01, with no value common along one axis.

**The [eight-row example](README.md).** The same fixed partition of the row indices is used before and after the edit. Before, the K join contains the path

    012 – 000 ~ 100 – 101 ~ 201 – 212

where a dash preserves k and a tilde is an R link. The endpoints agree on (x,y). No single axis covers the cycle. After the edit, the path

    002 – 000 ~ 100 – 101 ~ 201 – 202

works with every dash preserving both k and x. Its endpoints agree on y, so I already forces the extra pair. Every edge overlap now has x = 0. This proves transfer for arbitrary R by the criterion. [OneBit.lean](OneBit.lean) also proves this directly by retracting each key fibre onto its x = 0 rows.

**Why eight is minimal for this edit.** Assume the construction task's constraints on both sides. The three singleton overlaps are distinct, so they account for six rows. In a passing triangle, the three contexts have a common x because binary x cannot give three different contexts at one fixed y. At least one overlap must change. Flipping one x at key A can replace just one shared context, say on AB. Otherwise the triangle test could not change or a required overlap would disappear. The old and new AB contexts must both be present at B, which is unchanged. Besides the two overlap rows at B this requires a third row there.

Write the passing overlap contexts on AB, AC and BC as (u,c), (u,a) and (u,b) with distinct a,b,c. Before the edit the two shared contexts at A were (1−u,c) and (u,a). They agree on neither coordinate, so connectivity requires a third row at A as well. The total is at least 3 + 3 + 2. The displayed construction attains it. Seven rows can exhibit a failure without a paired successful edit.

## 5. What the counts mean

All counts are finite checks. They do not establish a priority claim or a probability of failure. An equivalence satisfying both premises must preserve context. A candidate relation is any equivalence refining context equality, including ones that later fail a premise.

| Present keys, binary x and y | Labelled domains | Candidate relations | Domains with a failure | Among those, connected fibres | Among those, connected fibres and overlaps |
|---|---:|---:|---:|---:|---:|
| 2 | 225 | 594 | 18 | 4 | 0 |
| 3 | 3,375 | 48,797 | 806 | 192 | 48 |
| 4 | 50,625 | 7,112,803 | 21,172 | 5,188 | 1,752 |

For three keys the last 48 split into 24 domains of size seven and 24 of size eight. Including binary domains with absent keys in the two-key case gives 255 domains and 624 candidates. For four keys [the independent check](cycle_check.py) enumerates equivalences as products of partitions within each context, computes the three joins directly and compares with the graph criterion. Relabelling multiplicities are included, not separate executions.

The [paired task](task/instruction.md) uses **ternary y**. [Its independent scan](edit_census.py) tests sets of rows, without weighting by row order. It finds 72 directed edits from failure to success on eight rows. It compares the task verifier against the direct calculation for 1,080 combinations of a failing witness and an eligible edit, including edits that still fail. The orbit counts directed edits. Witness relations are counted separately in §6.

## 6. Why the 72 edits are a single family

Use the notation of the minimality proof in §4. At equality A and B have three rows each, C has two. The third row at A must bridge (1−u,c) and (u,a) in two steps. The option (u,c) would duplicate the edited row after the flip, so this row must be (1−u,a). At B the two AB contexts and the BC context are forced. At C the two overlap contexts are forced.

The choice of ordered keys A,B,C, the ordering of a,b,c and the bit u therefore fixes the entire directed edit. Conversely the edited key A, the partner B sharing the old edited context and the overlap labels recover these choices. Every choice is a relabelling of the displayed example. There are 3! · 3! · 2 = 72.

[orbit.py](orbit.py) also checks equality of the two sets directly. It enumerates eligible input tables and successful edits using the support equations, then separately constructs the orbit of the reference edit by permuting the values of k, x and y. It counts the input set with its designated flip. The three distinct failure relations on each repairable input are not part of the edit. Row order and class names do not count as new edits. [Output](orbit-results.txt).

This suggests a control for future evaluations. Withholding a few labelled edits while disclosing a different one leaves a relabelling shortcut. A stronger design separates genuinely different construction families and tests the certificate on each candidate. We have not performed an evaluation of any model on these tasks.
