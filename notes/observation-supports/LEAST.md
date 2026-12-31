# When does every path have a least support?

[Four-page brief](Observation-supports.pdf) · [Pair theorem](PROOF.md) · [Direct enumeration](least.py) · [Results](least-results.txt)

We apply the two support equations of [ULAM.AI, Definition 3.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8) to a finite nonempty set D of distinct rows on a finite set A of fields. All projections and complements below refer to this fixed A. A least support is contained in every support. Cost and cardinality play no role.

## 1. The finite test

For each subset U of A and each unordered pair of distinct fields a,b in U, put

    W = U ∖ {a,b},    I = W ∪ {a},    J = W ∪ {b}.

Use each full row exactly once. Write it as (k,x,y,z), where k is its W tuple, x and y are its a and b values, and z is the tuple outside U. An empty tuple takes one value. At each key k collect the contexts (x,y,z) that occur there. Within any such set join contexts if they agree on x or agree on y. Make a graph on the keys, joining keys that share a full context.

**Theorem.** Every admissible path on D has a least support if and only if every test above meets all three conditions.

1. Each key fibre is connected.
2. Every nonempty overlap of two fibres is connected.
3. On each induced cycle of the key graph, including a triangle, a single x value occurs in every edge overlap, or a single y value does. The value may depend on the cycle.

For every Boolean decision to have a least determining set, condition 1 alone in all the tests is necessary and sufficient. For m ≥ 2 fields there are C(m,2) · 2^(m−2) unordered tests. At m = 0,1 there is nothing to check. This counts the tests only. Checking cycles may itself be expensive.

### Why the pair proof applies

For the more general case of two arbitrary views I,J, use k on their intersection, x on I ∖ J, y on J ∖ I, and z on the remaining fields. The [three-field proof](PROOF.md) applies with the following details.

At positive time, a step preserving I or J fixes k and either x or y, regardless of z. At nonpositive time the two equations force R to preserve (y,z) and (x,z), hence the whole context (x,y,z). In a join with E(I) one can move freely at fixed (k,x), including changes of z. The final meet requires agreement on (y,z). Consequently a marked link at one common context propagates to every other common context with the same x, even across different z values. Exchange x and y for J. Within the K join only the key is fixed on a within-key step, and the final meet requires the full context.

These are precisely the steps used for local propagation and paths in a slice. In the overlap and induced-cycle counterexamples, a pair of rows can be marked only at a shared full context. The chord and shortest-path arguments are unchanged. The three conditions are therefore exact for the pair, including when fields lie outside its union.

### Why deleting one field on each side suffices

For any path the family of supports contains A and is upward closed. The positive-time claim follows by inclusion. For t ≤ 0 suppose L ⊆ M and R = N_L(R). Then R preserves the complement of L. Both R and E(M) preserve M ∖ L. Thus any pair in N_M(R) is in R ∨ E(L) and agrees on M ∖ L and on the complement of M. It belongs to N_L(R) = R. The reverse inclusion follows because R preserves the complement of M.

A least member of an upward-closed finite family forces closure under intersection. Conversely, suppose two supports S,T have an unsupported intersection. Choose an inclusion-maximal unsupported set W containing it. Choose a in S ∖ W and b in T ∖ W. Both exist by upward closure, and they are distinct. The sets W ∪ {a} and W ∪ {b} are supports by maximality, yet W is not. This violates the test on U = W ∪ {a,b}. If all tests pass, the intersection of all supports is itself a support.

The same family argument applies to determining sets for a fixed Boolean question. The [component indicator argument](PROOF.md) gives the positive-time assertion for all Boolean questions.

Testing only U = A would miss D = {000,111}. Here every two distinct two-field views intersect in a field separating the rows. Yet two singleton views separately determine the first bit and their empty intersection does not.

## 2. The four exceptions on the three-bit cube

**Claim.** Among nonempty subsets of the three-bit cube on which every Boolean question has a least determining set, the only ones on which some path lacks a least support are the four ways to delete an antipodal pair.

**Proof.** Condition 1 already holds in every test by hypothesis. With three fields, W has at most one field, hence at most two keys. There are no cycles. For a failure we need two keys with a disconnected overlap. This requires U = A. In a binary square the only disconnected nonempty sets are pairs of opposite corners. Each fibre must contain at least one of the other two corners to be connected. The two fibres cannot use the same one because that would connect the overlap. Thus they each have exactly three elements, with opposite corners missing from opposite faces. This removes two antipodal vertices of the cube.

Conversely, deleting opposite vertices leaves a six-cycle under single-bit moves. Each two-dimensional face retains a connected three-vertex path. When W is empty, a single-bit move always preserves at least one of a,b, so the six-cycle gives connectivity even with an outside field. When W has one field, the three-vertex paths give it in each fibre. Thus every condition 1 holds. Opposite faces have a disconnected overlap, so condition 2 fails. This proves the claim.

For example, delete 010 and 101. With I = {k,x} and J = {k,y}, take R with just one nonsingleton block {000,100}. At t ≤ 0 the two premises hold. The key-only operation adds 011 ∼ 111. A path takes equality through −1, R on (−1,0], and the universal relation after 0. It has both supports and lacks their intersection. Restoring either deleted vertex removes the obstruction. All seven-row domains pass the full test.

| Questions on the domain | Passing nonempty subsets out of 255 |
|---|---:|
| Every Boolean decision has a least determining set | 131 |
| Every equivalence passes all nonpositive-time support implications | 209 |
| Every admissible path has a least support | 127 |

[least.py](least.py) checks the support equations directly on all 21,146 pairs of a nonempty table and a partition of its rows. For each sign and partition it tests whether the intersection of all supporting sets is supported. It separately compares all 28 distinct pairs of views with the six reduced tests. A failure for one partition can be placed on a single step of a path as in [the pair proof](PROOF.md). Conversely, a path's family of supports is an intersection of pointwise families, so the finite test suffices. The geometric proof explains the difference of four. Section 4 gives a second derivation of 131 and 127.

## 3. Why a field outside both views matters

In order kxyz use I = {k,x}, J = {k,y} and K = {k}. Here only the bit z on the fifth row changes.

    Before    0000   0010   0111   1000   1011   1111
    After     0000   0010   0111   1000   1010   1111

All observed values in I, J and K agree row by row between the two tables. Both satisfy the positive join identity. The full contexts common to the two keys change from {000,111} to {000,010,111}. The new context joins one by equal x and the other by equal y.

With the sole nonsingleton block {0000,1000}, both premises hold before the change and N_K adds 0111 ∼ 1111. After the change N_I already adds 0010 ∼ 1010. No replacement witness can exist because the overlap is now connected and there is no cycle. This statement concerns the displayed pair of views. It does not say that all other views on the second table work.

This is why the test uses complete rows. Projecting away z gives identical three-column input in both cases. The complement in the nonpositive equation still uses z.

[Additional calculations](least-results.txt) compare the nonpositive criterion to direct enumeration on all 65,025 binary four-field tables with both keys present. Projecting away z and keeping distinct projected rows changes the verdict for the fixed pair on 6,272 tables. Counts include key-labelling multiplicities. The eight-row construction in [the task](task/instruction.md) also passes a separate comparison for all 256 assignments of an extra bit on each side.

The [Lean development](formal/README.md) proves the general two-view and least-support criteria in §1. The classification of exceptional cube domains and the counts in §§2–4 have written proofs and separate finite checks. The [integer count-table result](Margins.lean) and the two concrete edit proofs have distinct scopes.

## 4. Counting 131 without enumeration

For a subdomain of the binary cube, every Boolean question has a least determining set exactly when the intersection with each coordinate face of every dimension, including the entire cube, is connected by single-bit steps whenever nonempty.

Indeed the positive identities express equality on any fixed fields W as the join of equality on W plus a and on W plus b, for two distinct remaining fields. Recursing down to one free field decomposes a connection into single-bit steps preserving W. Conversely, a single-bit step in a cell of common fields preserves at least one of the two views. This proves the equivalence.

| Occupied vertices | Connected possibilities with all faces connected | Count |
|---:|---|---:|
| 1 | Any vertex | 8 |
| 2 | One edge | 12 |
| 3 | A vertex with two chosen neighbours | 24 |
| 4 | A face, a three-leaf star, or an induced three-edge path using three axes | 6 + 8 + 24 |
| 5 | Complement of a three-vertex corner | 24 |
| 6 | Complement of an edge or of an antipodal pair | 12 + 4 |
| 7 | Delete one vertex | 8 |
| 8 | The cube | 1 |

At size four a connected triangle-free induced subgraph is a square or one of the two tree types. A path starts with the choice of its middle edge. The two outer edges must be on different axes to avoid closing a square. There are 12·2 such paths. The listed shapes all have connected intersections with faces.

At size five, two of the three missing vertices have the same parity, hence lie on a diagonal of a face. The third missing vertex must be on that same face to avoid a disconnected diagonal. The remaining vertices consist of the opposite face plus one neighbour. At size six the only forbidden deletion places both missing vertices on a face diagonal. Together these cases give 131, and §2 removes exactly four to give 127.
