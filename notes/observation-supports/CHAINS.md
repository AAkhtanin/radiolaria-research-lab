# Which step of the product argument survives?

[Overview](README.md) · [Transfer of supports](LEAST.md) · [Single choices](CHOICES.md)

[ULAM.AI, Lemmas 3.1 and 3.3 and Proposition 3.4(a)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8) use a product. On a nonempty finite relation D one can separate recovery of a partition, transfer of path supports and sufficiency for individual decisions. We refer throughout to the restricted equations in [the pair proof](PROOF.md). All complements are taken in the fixed field set.

## Recovering a partition on the observed keys

Fix a field set I. For a key u in the projection of D onto I, let Cᵤ be the set of complementary tuples z such that (u,z) occurs. Join two keys in a graph if they share at least one such z. Given a partition π of the observed keys, write π̃ for its pullback to D.

The identity

    (π̃ ∩ E(Iᶜ)) ∨ E(I) = π̃

holds exactly when each block of π induces a connected subgraph. Indeed, contracting E(I) identifies the rows of each key. The other steps join just the keys in a common block that have a common context. Taking the join leaves the connected components of each block. The identity holds for every π precisely when the key graph is complete, by testing a block containing just two arbitrary keys.

A path may have a least support even when we cannot recover an earlier partition this way. Take D = {000,001,011,111}, let I be the first and last fields, and group keys 00 and 11 together, leaving 01 alone. Their available middle bits are {0}, {0,1}, {1}. The grouped endpoints have no shared value. Requiring agreement on the middle bit reduces the lifted partition to equality, just as for the discrete partition. With equality through −1, these two alternatives up to and including 0 and the universal relation thereafter, the two different key chains give the same restricted path.

## The binary case

For a set of binary rows, recovery for all I and all π holds if and only if there is a bit string b toward which one may reset **any one coordinate of any present row** without leaving D.

For necessity take I to omit only i. The sets of available i-values intersect pairwise. For subsets of a two-element set this forces a common value bᵢ. Do this separately for each i. Conversely, reset all the complementary coordinates to b. Every key now has the same available context. This implication from pairwise to total intersection need not hold on a larger alphabet.

The reset property implies the three [graph conditions](LEAST.md). Each layer and each nonempty overlap stays inside itself under resets of the context coordinates. One coordinate at a time gives a path by steps preserving x or y. All keys have the same reset context, which supplies one value on every edge of every cycle.

On three bits this gives **103** nonempty domains. Count by the number of essential coordinates of the membership function. For a fixed orientation, a decreasing function depending on all of one, two or three variables has 1, 2 or 9 possibilities. For the last number, the antichains of a three-element power set have counts 1, 8, 9, 2 by size (the nine pairs consist of three pairs of singletons, three pairs of doubletons and three complementary mixed pairs). Remove two constant functions, three one-variable choices and six two-variable choices from 20. Every essential coordinate has exactly one orientation. Including the whole cube gives 1 + 3·2 + 3·4·2 + 8·9 = 103.

## Four different universal guarantees

Each row asks for a guarantee across *all* inputs of the stated kind on the given domain. The counts concern nonempty subsets of a labelled three-bit cube.

| Guarantee on the domain | All 255 domains | Among the 35 with all pair projections full |
|---|---:|---:|
| Least view for every single-choice labelling (ONE) | 20 | 0 |
| Recovery of every partition on every observed key set | 103 | 9 |
| Least support for every admissible path | 127 | 9 |
| Least view for every Boolean question or exact answer list (ALL) | 131 | 13 |

The inclusions run down the table. ONE forces a singleton or an edge. These have a reset string. The reset argument above gives the next inclusion. Positive-time transfer gives the last. Counts of 20, 127 and 131 follow from [CHOICES](CHOICES.md) and [LEAST](LEAST.md). The chain of four rows above passes the path criterion. In particular its faces are connected, and it is outside the four six-row exceptions. It lacks a reset string.

For the final column, holes form an independent set in the cube. If two have distance two, a square face retains just the opposite diagonal, preventing Boolean transfer. The remaining cases have no hole, one hole, or two opposite holes, giving 1+8+4. The last four are precisely the failures for paths. The first nine have a reset string (choose the antipode of the lone hole if present). A singleton or an edge cannot have full pair projections.

**Why a fixed pair gives different numbers.** For kx,ky → k alone each of the two xy squares must be empty, a point, or an edge for universal ONE transfer. That gives 9²−1=80 domains. For exact answers, only the two disconnected diagonals are excluded per square, giving 14²−1=195. The additional path requirement removes four cases. A disconnected overlap of two connected layers must be a diagonal, with a different third vertex in each layer. There are two diagonals and two assignments of third vertices. Thus 191 domains pass this fixed path test. These counts measure domains. The 4,928 and 1,248 in [the labelling calculation](CHOICES.md) count labelled inputs.

The recovery argument and counts derived here are written consequences. We have not formalised them in Lean. The product statements in the source are unaffected.
