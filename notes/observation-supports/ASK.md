# Choosing the next question from the reports alone

[Eight-record example](ONE-QUESTION.md) · [Lean for the example](formal/Queries.lean) · [Query rule and independent checker](orbits64.mjs) · [Output](orbits64-results.txt)

An owner holds a table on four bits k,x,y,z. A reader has counts for kxy, kxz and yz, without shared row IDs. The decision is whether supports kx and ky always transfer to k on the **occupied rows**. Multiplicities count in the reports. The transfer test uses each distinct full row once. Separately identifiable duplicate events would require a different model.

### The answer does not have to identify the table

In the [worked case](ONE-QUESTION.md), three completions D₀,D₁,D₂ are possible when repetitions are allowed. Only D₀ fails transfer.

| Question | D₀ | D₁ | D₂ | Separates failure from success? |
|---|---|---|---|---|
| Is 0100 present? | No | Yes | No | Only with distinct rows |
| Is 1000 present? | Yes | No | No | Yes |
| Is 1011 present? | Yes | No | No | Yes |
| Is 1001 present? | No | Yes | Yes | Yes, reverse the decision |
| Is 1010 present? | No | Yes | Yes | Yes, reverse the decision |

These four are **all** the row-membership questions that still work with repeats. With distinct rows the four in block 01 also work. Lean derives the completions and query sets directly from 16 natural-valued cell counts. Their transfer verdicts follow from the graph argument and are also checked independently below.

One answer is necessary because D₀ and D₁ have identical reports. A no to 1000 settles the guarantee without distinguishing D₁ from D₂ when repeats are possible. A yes identifies D₀. There is no extra distinction within either decision class. Any deterministic message that always settles the decision must separate the two classes, so this question attains the coarsest sufficient partition here. This is relative to the stated side information and the deterministic decision. It confers no authority to ask the question.

[Two pair histograms suffice](TWO-REPORTS.md) under this promise. The proof below starts with the full three reports and establishes the four normal forms used there.

### A rule that survives relabelling

Take exactly the 64 distinct report triples from the [controlled eight-row construction](ONE-QUESTION.md#exactly-eight-rows-and-four-bit-changes-under-the-original-controls). The reader knows the class. Only the three reports are supplied to the selector. The size of the hidden overlap, the true convention and the actual completion are withheld. The rule is **local to this family**.

1. Sum kxy over k. Exactly one xy position R = (x₀,y₀) has size three. At R one key has count two. Take k₀ to be the other key, of count one.
2. At the opposite x value, examine both kx blocks. One has counts (1,1) for y and (1,1) for z. In the other block only one z value occurs. Call it z₀.
3. Ask whether (k₀,x₀,y₀,z₀) occurs. A yes means transfer fails. A no means it holds.

In the displayed case the size-three position is 00, its singleton key is 1, and the fixed z is 0. The rule recovers 1000 without starting from the row name.

### Why it works

Use global bit complements independently on k,x,y,z. These transformations rename values and preserve the question. They let us make R = 00, make the edited key there 0 and make its z change from 0 to 1. The lost position is 11. The gained neighbour is either 01 or 10. The two edits at each fixed x have the same key because kxz is fixed. At x=1 this key can be either 0 or 1.

The other key at 11 has z=0, matching before the change. When the gained position is 10, its other key has z=0 too, matching after the change. When the gained position is 01, the other key at x=1 contains only the row at 11. This proves step 2 in both cases. The row asked for in normal form is 0000. It is present on the failing table and absent on the successful one.

It remains to handle repetitions. The two changing kx blocks are permutation matrices in yz. The remaining blocks have sizes three and one if the gained neighbour is 01. In the size-three block a repeated cell is then possible. The original block has 00,01,10 in yz, and the only alternative has 00,00,11. Keeping the yz counts forces both changing blocks off the diagonal. This third completion omits the queried row and leaves only the 110 context in the overlap. Both layers remain connected. If the gained neighbour is 10, the two fixed blocks each have one constant coordinate and cannot change. There is no third completion.

Hence there are four orbits of size 16 under **independent global bit complements with field roles fixed**. The two invariants are which axis the gained neighbour shares with R and whether the edited keys at the two x values coincide. All four normal forms occur. The normalisation fixes all four bits uniquely. This group is specified deliberately. Allowing more transformations can change an orbit count.

| Gained neighbour shares | Labelled reports | Completions per report with repeats | Robust membership questions |
|---|---:|---:|---:|
| x with R | 32 | 3 | 4, all in the changing block at x₀ |
| y with R | 32 | 2 | 8, all in the two changing blocks |

**Check.** Run `node orbits64.mjs` with Node 18+. The program constructs the four representatives and their 16 relabellings, checks uniqueness of the reports, solves each reported block again and tests all 160 resulting completions. It compares the selector against the two fixed-point equations via explicit equivalence joins. Both premises force equality of xyz, so only subsets of common-context links need testing. This is a complete reduction for two binary keys. It is a different method from the earlier [all-partition check on the three worked tables](overlap-results.txt).

### A possible held-out exercise

Give the solver the three reports and a rule for allowed queries. Require a row, a decision for each answer, two indistinguishable tables that defeat the original question when the convention changes, and an account of what the replacement discloses. A grader can compute the set of completions and reject a single contrary pair. In some inputs the original query may survive. The grader should accept a correct proof of survival.

Keep a whole structural family out of development. The 72 three-key repairs in the [separate construction task](task/instruction.md) form one relabelling orbit and test a cycle. The two-key family here tests connectivity of a shared context set. This public material is a worked design, with no model score or private evaluation claim.
