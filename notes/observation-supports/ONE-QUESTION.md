# Six pair reports, two possible tables, one question

[Overview](README.md) · [Graph criterion](LEAST.md) · [Binary subspaces](THREE-LINES.md)

**What does the reader have to learn?** Four binary fields are named k,x,y,z. Full rows are distinct, with no cross-report row identifiers. The reader has exact counts for kxy and kxz and for every pair, including yz. We ask whether supports kx and ky always transfer to k, their intersection, for paths on the actual rows under the restricted [Definition 3.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8). A guarantee for this fixed pair is the target.

The table populations below are alternatives. Their displays are aligned to make the differences easy to see. This alignment is unavailable to the reader.

| kx | D₀, hidden full rows | D₁, hidden full rows |
|---|---|---|
| 00 | 0000 0001 0010 | 0000 0001 0010 |
| 01 | 0101 0110 | 0100 0111 |
| 10 | 1000 1011 | 1001 1010 |
| 11 | 1110 | 1110 |

## What both readers receive

| Count report | Entries in lexicographic order |
|---|---|
| kxy | 2, 1, 1, 1, 1, 1, 0, 1 |
| kxz | 2, 1, 1, 1, 1, 1, 1, 0 |
| yz | 2, 2, 3, 1 |

The two three-field reports give the other five pair reports by summing. In each changing block the two y values are 0 and 1, as are the two z values. One block changes from diagonal to off-diagonal while the other does the reverse. Thus the yz counts survive too.

**Exactly two completions.** In block 00 the repeated y=0 forces both z values, since full rows are distinct. The third row must have y=1,z=0. Block 11 is fixed. Subtracting these four rows from yz leaves one of every pair. Blocks 01 and 10 must each be a two-by-two permutation matrix, so one is diagonal and the other off-diagonal. These are exactly the two choices shown. Allowing duplicate full rows or providing a common row identifier changes the inference problem.

## Two different answers to the path question

A context is a full triple xyz. Within a layer k join contexts sharing x or y. In both tables each layer is connected. With only two keys there is no cycle test. By the [pair proof](PROOF.md) the remaining test is connectivity of the common contexts.

| Domain | Common contexts at both keys | Consequence |
|---|---|---|
| D₀ | 000 and 110 | Neither x nor y agrees. Transfer fails. |
| D₁ | 001 and 010 | Both have x=0. Transfer holds. |

Even revealing that the overlap has size two cannot settle the question. Here is the direct argument. Put N_S(R) = (R ∨ E(S)) ∩ E(Sᶜ), with E denoting equality on fields and ∨ the join of equivalences.

In D₀ identify only 0000 with 1000 in addition to equality. Neither N_{kx} nor N_{ky} adds a pair. N_k also identifies 0110 and 1110. Use equality up to −1, this equivalence on (−1,0], and the universal relation at positive times. This path witnesses failure.

In D₁ the two nonpositive premises require R to preserve the whole context. Its only possible nontrivial links are the two common contexts. If either is present, closure at fixed x already forces the other, so R contains both or neither. In either case N_k(R)=R. Positive-time transfer follows from the connected layers in both tables.

**The next question.** If authorised, ask the owner of the full relation “Does row 0100 occur?” No selects D₀, yes selects D₁. Zero extra information cannot work for both. One binary answer therefore attains the minimum for this question on this domain. A bit can identify the whole hidden table when only two completions remain. Sufficiency confers no permission to disclose it.

## A second question survives a change of convention

Allow repeated rows in the count reports. Evaluate the path equations on **distinct occupied rows** after reconstruction. A third completion appears.

    D₂ = 0000 0000 0011 0101 0110 1001 1010 1110

There are no others. The only new choice in block 00 is to double 0000 and include 0011. After removing this block and 1110 the remaining yz counts are (0,2,2,0), forcing both variable blocks off the diagonal. The overlap of D₂ is just {110}. Each layer is connected, so the fixed-pair implication holds.

| Input | 0100 present | 1000 present | Does support at kx and ky always imply support at k? |
|---|---|---|---|
| D₀ | No | Yes | No |
| D₁ | Yes | No | Yes |
| D₂ | No | No | Yes |

**“Does 1000 occur?” works under both conventions.** A yes witnesses the failing case. A no establishes the guarantee and, when repetitions are possible, leaves two tables open. The original question about 0100 has the same answer on D₀ and D₂. A grader that silently assumes distinct rows would accept an insufficient test for the enlarged problem.

We checked this directly against every partition of the occupied rows. There are two failures among 4,140 partitions on D₀, zero among 4,140 on D₁, and zero among 877 on the seven occupied rows of D₂. This says nothing about paths on separately identifiable duplicate occurrences. See [the independent checks](overlap_check.py) and [their output](overlap-results.txt).

## Exactly eight rows and four bit changes under the original controls

Assume binary fields, distinct full rows, fixed kxy counts, fixed xz and yz counts, connected layers at both keys and exactly two shared full contexts in each table. Require a change from a disconnected overlap to a connected overlap. These assumptions are a subset of the controls above.

For each xy write Δ(x,y) for the change in the number of rows with z=1 over both keys. The two pair reports force zero row and column sums. The four changes are d,−d,−d,d in square order.

Initially the two shared contexts have opposite xy positions. They cannot finish at the same xy as each other since this would require both z values at both keys there, already forced by kxy before the edit. To become connected exactly one of the two original xy positions must remain shared. Replacing both gives the other diagonal. A lost or gained position must have one row at each key, since a doubleton on one side would always share the other side's z. Exactly one of the two z values changes there. Thus |d|=1.

At the retained xy position, one row on each side would allow only an even change while maintaining equality. The odd change requires at least three rows. The lost and gained positions require at least two each. The fourth requires at least one. In fact these are exact. Four at the retained position cannot change. At the fourth position both keys with one entry each would have opposite z values in both tables and hence a constant sum of one. Two entries on a single key would also give a constant one. Thus only a singleton works. The sizes must be 3+2+2+1=8, and exactly one z at each xy changes after matching by kxy.

**Counting these pairs.** Choose the retained corner (4), the gained neighbour (2), the sign of its change (2) and the key of the changed bit at each corner (16). The alternating signs fix every edit. At the retained corner the other key has both values, at the lost and gained corners the other key matches the value before and after the edit respectively. At the last corner there is just the edited row. Each layer contains the first three corners, so connectivity holds. This gives 256 ordered failure-to-success pairs. Fixing kxz as well forces the two changes at each x to occur on the same key. This leaves four key choices and **64 pairs**.

In each of these 64 cases the two changing kx blocks have one entry for each y and each z. If the gained corner shares x with the retained corner, the fixed blocks have sizes three and one. If it shares y instead, they have sizes two and two, with y constant in one block and z constant in the other. In both cases the distinct-row fillings are forced by their margins. The residual yz report forces opposite diagonals in the changing blocks. Thus each pair has a different report triple with exactly two distinct-row completions even if the overlap size is withheld.

A further finite check permits multiplicities on these same 64 triples. For 32 the two original completions remain alone, with eight separating row-membership queries each. For the other 32 there are three completions, one failing and two passing, with four separating queries each. This is a count of labelled inputs. It does not imply 64 structurally different tasks.

The [selection rule](ASK.md) explains this split, shows how to choose the question from the reports and checks every completion. [Queries.lean](formal/Queries.lean) covers the three worked completions and their separating questions.

## Why this differs from our other eight-row exercise

The [original task](task/instruction.md) uses three keys. A missing common coordinate around a triangle causes the failure. Its [72 labelled repairs](orbit-results.txt) are one relabelling orbit. The example here has two keys, so the obstruction occurs entirely within one overlap. Permuting key names cannot transform one mechanism into the other.

One could ask a solver for two completions of identical reports, a witness on one, a proof of transfer on the other, and a separating query. A new evaluation would need fresh, undisclosed families and an independent grader. This example is a public design candidate with a written proof and finite checks. The earlier three-key verifier applies to a different exercise. The new Lean arithmetic covers the worked counts and questions. No model was scored on this design.
