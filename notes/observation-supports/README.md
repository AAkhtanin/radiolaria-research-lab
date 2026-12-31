# Two successful checks can require disjoint laws

Andrii Akhtanin · Radiolaria Research Lab · Green Mathematics 3.0 · Research note, 31 December 2026

[One-page example](Two-checks.pdf) · [Proof and sharp bound](DUAL.md) · [Eight-record exercise](ONE-QUESTION.md) · [Lean 4 proof index](formal/README.md)

In [ULAM.AI’s Example 6.5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18), three lines in a plane give pair laws with no joint distribution. Add a common direction p to the three lines spanned by q, r and q+r, and leave a fourth direction s unused. Now all three pair laws are uniform. They admit a whole segment of joint distributions.

**Two natural checks pick opposite ends of that segment.** Each pair disagrees with probability 1/2, and any nonconstant binary triple has exactly two disagreeing pairs. The constant outcomes 000 and 111 therefore share a total probability of 1/4.

| Additional requirement | Where the quarter goes | Result in the original labels |
|---|---|---|
| Match the triple intersection | All at 111 | Uniform on the four odd-parity triples |
| Match the intersection of the annihilators, then complement all bits | All at 000 | Uniform on the four even-parity triples |

The laws have disjoint supports. More generally, whenever both checks are separately feasible in dimension N > 0, their laws have [total variation distance 4δ/N](DUAL.md#the-exact-distance), where δ = dim((A+B) ∩ C) − dim((A ∩ C) + (B ∩ C)). Four is the smallest dimension in which the two checks can both succeed and disagree.

### From a common explanation to a decision

In [Radik](ENGINEERING.md), independent participants supply observations. We need to know when the observations fit a single explanation and which additional fact could settle a decision.

- **What can the observations determine?** In [six dimensions](FOUR.md), the pair laws determine a single joint law even though four geometries remain possible. The two counting results below quantify related ambiguities.
- **When is there a least support?** We applied both equations of Definition 3.2 to a finite set of distinct rows. The [graph criterion](LEAST.md) is necessary and sufficient for every admissible path to have a least support. The [Lean proofs](formal/README.md) cover that theorem and specific arithmetic results. The geometric arguments and counting formulas have written proofs.
- **Can the reader choose the next question?** Allowing duplicate rows changes which question settles the [eight-record example](ONE-QUESTION.md#a-second-question-survives-a-change-of-convention). Across the specified family of 64 report triples and 160 completions, [only one of 15 fixed pairs of histograms](TWO-REPORTS.md) lets the reader both choose a row to ask about and interpret the answer immediately. The pair is xy and kz.

## One joint law, four geometries

[One-page summary](Four-geometries.pdf) · [Proof over any field](FOUR.md) · [Exact counts](CENSUS.md) · [Lean proofs](formal/README.md) · [Choosing a question](ASK.md)

In [ULAM.AI's Example 6.5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18), three lines give pair laws with no joint distribution. We used their plane twice in six dimensions. The three pair laws now determine a **unique joint distribution**. With A and B fixed, we can independently change whether A, B and C share a line and whether their sum fills the ambient space. Even all intersection dimensions together can miss the second change.

[See all four choices of C](FOUR.md#four-choices-in-dimension-six). Each pair has law (1,2,2,1)/6. The expected number of disagreements is two, the maximum on a binary triple. This forces the two constant cells to be empty and each remaining cell to have mass 1/6.

| Labelled triples of strictly positive integer pair tables of total 12 | Reports | What the reports leave open |
|---|---:|---|
| Unique joint law | 462 of 1,848 | Both the common dimension and the codimension of the span can vary independently. |
| No joint law | 148 of 592 | These still arise from actual subspaces. Removing a forced number of three-line planes restores a unique joint law. |

Each fraction is exactly one quarter whenever its class is nonempty. We count reports with matching one-bit totals, with membership labels fixed. [Why two quarters arise](FOUR.md#two-quarters-with-different-denominators) · [What changes when zeros are allowed](CENSUS.md#what-changes-when-zeros-are-allowed) · [Numbers through N=18](census-results.txt).

For the original development start with the [two-page introduction](Three-lines.pdf), [six-dimensional example](THREE-LINES.md) and [two intervals with the first counting argument](RANGE.md). The [one-page summary](Four-geometries.pdf) and [formal proof index](formal/README.md) cover the subsequent extensions.

The six occupied rows give a second distinction. Every exact Boolean decision has a least view on them. Yet a path can lack a least support when we apply Definition 3.2 to those rows. This changes the product assumption in the paper. The original proposition is untouched.

A separate, practical problem arises when a grader assumes all rows are distinct. With the same counts, allowing repetitions can invalidate the question “Does 0100 occur?” A different question, “Does 1000 occur?”, works in both settings. We give [the three completions and the exact decision](ONE-QUESTION.md#a-second-question-survives-a-change-of-convention). This is our own example. [ULAM.AI’s year-end review](https://www.ulam.ai/2026-for-ulam-ai) describes a different grading problem where a convention mattered.

For the eight records, a negative answer to 1000 settles the guarantee while leaving two tables possible under the repeat convention. [An explicit rule](ASK.md) chooses the appropriate question from the reports alone on all 64 inputs in this family. We checked all 160 completions. These questions arose while working on [Radik](https://radiolaria.dev/understand/radik-math-3/).

### Where to go next

- [Two reports fixed, one changed](THREE-LINES.md#3-vary-one-report-then-keep-even-that-report-fixed) · [Counting completions from margins](COUNTS.md) · [Partition recovery](CHAINS.md)
- [Two tables, six identical pair reports and one decisive bit](ONE-QUESTION.md) · [One edit family with 72 labels](PROOF.md#6-why-the-72-edits-are-a-single-family)
- [How these ideas entered Radik](ENGINEERING.md) · [119, 120 and 122 books](tariff.html) (download the HTML to use it locally)
- [Arithmetic of the two ranges](Range.lean) · [A distance test in higher dimensions](COUNTS.md#a-distance-test-for-arbitrary-dimension)

## The symmetric count experiment

[Four-page technical brief](Observation-supports.pdf) · [Margin proof](MARGINS.md) · [Least supports](LEAST.md) · [Graph proof](PROOF.md) · [ONE and ALL](CHOICES.md) · [Radik experiments](ENGINEERING.md) · [Construction task](task/instruction.md)

Give each of three pairs of bits the same four counts in the order 00, 01, 10, 11. How much do those three reports tell us?

| Counts in each report | Possible joint count tables |
|---|---:|
| 1, 5, 5, 1 | 0 |
| **2, 4, 4, 2** | **1** |
| 3, 3, 3, 3 | 4 |

All three experiments have total 12, full pairwise projections and the same one-bit counts (6,6). The middle row forces two copies of every nonconstant triple. On those six occupied vertices, every Boolean decision has a least determining set, yet there is an admissible path with no least support.

**This coincidence is exact.** The occupied sets of uniquely recoverable binary three-way tables with all twelve two-way counts positive are precisely the four exceptional domains below. The [proof](MARGINS.md) uses alternating changes around the cube. [Margins.lean](Margins.lean) proves the count criterion for arbitrary natural entries. The comparison to paths is a separate written proof.

## Where the questions came from

In *Shtukas over Spec ℤ*, ULAM.AI gives [pair laws in §2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6). Its [three-lines example](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18) asks for three binary variables whose pairs disagree. Recode the middle bit and this is exactly [Radik’s published consistency test](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/exercises/run.py#L76-L92) at the level of allowed pairs. The varying counts above are our experiment. [All three rows can be realised by ordinary subspaces](MARGINS.md#5-can-the-three-reports-themselves-come-from-subspaces) even though one of them admits no ordinary probability coupling.

In [Appendix C, p. 58](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=58) of *Shtukas over Spec ℤ*, ULAM.AI reports an exhaustive check of support intersection in a finite model with three coordinates. We kept three coordinates and asked which restrictions on the allowed rows preserve the intersection step of [Proposition 3.4(a)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8). We use the two support equations of Definition 3.2 on a finite relation. The paper works on a product. Its proposition is unaffected.

## Four ways to fail

Of the 255 nonempty subsets of the three-bit cube, **131** give every Boolean question a least set of determining fields. Only **127** give every admissible path a least support. Least means contained in every other sufficient set.

**The four exceptions are exactly the four ways to remove two opposite vertices.** The middle case above deletes 000 and 111. For the following equivalent example, complement the middle bit, so the deleted rows become 010 and 101. Write rows as kxy. The two faces at k = 0 and k = 1 contain the contexts {00,01,11} and {00,10,11}. Both are connected by moves keeping x or y fixed. Their overlap {00,11} is disconnected. The six remaining vertices form a cycle.

Let R identify 000 with 100 and make no other nontrivial identification. The two nonpositive-time tests for {k,x} and {k,y} leave R unchanged. Their intersection {k} forces 011 and 111 together. Set the path to equality through −1, R until and including 0, and the universal relation thereafter. This path has no least support. Restoring either deleted row makes every path on that table admit a least support.

The [proof of the four exceptions](LEAST.md#2-the-four-exceptions-on-the-three-bit-cube) uses the geometry of a square. The [calculation](least-results.txt) checks all 21,146 nonempty pairs of a table and a partition of its rows. For arbitrary finite tables the [general theorem](LEAST.md) reduces existence of least supports to tests of pairs obtained by deleting one different field from the same subset.

## A bit neither view sees

Now fix the two views {k,x} and {k,y} on four fields. Flip only the final bit of one row.

    kxyz    0000   0010   0111   1000   1011   1111
    kxyz    0000   0010   0111   1000   1010   1111

Both views and their intersection have identical values row by row across the two tables. The join identity for positive time holds on both. Yet the nonpositive-time implication for this pair fails on the first and holds for every equivalence on the second. The complement in Definition 3.2 still sees the fourth bit. [Explanation](LEAST.md#3-why-a-field-outside-both-views-matters) · [Lean proof](HiddenBit.lean)

## A construction task with a fixed overlap graph

What happens if every pair of keys shares exactly one context and we insist on staying in three fields? This time k and y have three possible values, and x is binary. The [task](task/instruction.md) asks for a single x flip that reverses the implication while preserving the overlap counts. The minimum size under those conditions is eight rows. Here is one solution.

A row is a triple (k,x,y). The table lists the available contexts xy at each key k. Compare I = {k,x}, J = {k,y} and their intersection K = {k}.

| k | Before | After |
|---|---|---|
| 0 | 00, 10, **12** | 00, 10, **02** |
| 1 | 00, 01 | 00, 01 |
| 2 | 01, 02, 12 | 01, 02, 12 |

Every pair of keys shares exactly one context. None is common to all three. The unlabelled overlap graph is the same triangle. The only edit is 012 → 002. All (k,y) observations stay fixed.

Let E(L) be equality on L, write ∨ for the equivalence closure of a union, and let

    N_L(R) = (R ∨ E(L)) ∩ E(fields outside L).

Use the same partition R of the indexed rows in each test. Its only nonsingleton classes are {000,100} and {101,201}. The table shows **new unordered pairs** added by each operation to this R.

| Domain | N_I | N_J | N_K | Does the implication hold for every R? |
|---|---|---|---|---|
| Before | none | none | 012 ~ 212 | No |
| After | 002 ~ 202 | none | 002 ~ 202 | Yes |

Checking only N_K can be misleading. **N_K still adds a pair after the edit.** Now N_I already adds it, so this R no longer satisfies both premises. The [Lean proof](OneBit.lean) goes further and rules out every replacement witness on the second table.

On the triangle, the shared contexts along 0–1, 1–2 and 2–0 are 00, 01, 12 before the edit and 00, 01, 02 after it. Only the latter cycle can be traversed at one fixed x. That is what makes a key-only identification visible to the I test.

## The finite criterion

Join contexts when they agree in x or y. Form a graph on keys, drawing an edge when their context sets overlap. For this pair I,J, intersection is preserved for every admissible path on the restricted table exactly when

1. every key fibre is connected,
2. every nonempty pairwise overlap is connected, and
3. on each induced cycle, including triangles, one value of x occurs in every edge overlap or one value of y does. The other coordinate can vary from edge to edge.

The first condition handles positive time. The other two handle nonpositive time. [Proof, smaller witnesses and scope](PROOF.md). The [complete finite-table criterion](formal/README.md) now has a Lean proof, including both implications and the reduction to a least support. The two Lean edit proofs cover their respective pairs of concrete domains. Margins.lean treats arbitrary natural counts.

## Why a runtime led us here

[Radik](https://radiolaria.dev/understand/radik-math-3/) has to decide which fact to request from an independent participant. A buyer might need to know only whether an order fits a budget. What can the buyer discard if either of two observations settles the decision?

Under [Gutenberg tariff A.1](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/gutenberg/NOTE-EN.md), fix the run size and vary the integer paper density over 130–179 g/m². The prices are synthetic. In each row below the limit is €1,530.

| Copies | What the buyer can infer |
|---|---|
| [119](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/gutenberg/NOTE-EN.md#L55-L63) | At 96 billable kg the price can be €1,333 or €1,571. The box count decides. |
| [120](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/gutenberg/cuts.tsv#L1421) | Either observation decides. Billable kg also determine the box count. |
| [122](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/gutenberg/cuts.tsv#L1463) | Either observation decides. Neither determines the other. Seven and eight boxes can both weigh 82 billable kg. Eight boxes span 82–92 kg. |

At 122 copies, at most eight boxes and at most 92 billable kg define exactly the same 35 affordable densities. The other 15 are over budget. The fields have an empty intersection, yet the corresponding equivalence relations have a join with exactly two classes. These classes recover precisely the budget decision. The [interactive page](https://radiolaria.dev/understand/radik-math-3/zh2/) shows 119 and 120. Download and open [tariff.html](tariff.html) locally to explore all three, including 122. Run [tariff.py](tariff.py) for the arithmetic.

This is a Boolean observation problem. The eight-row support experiment above is a separate finite construction. The printed orders are not its rows. The [published Lean proof of the Boolean criterion](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/gutenberg/lean/Connectivity.lean#L73-L136) and the new proof establish different statements.

## Asking for one answer changes the guarantee

On the full cube, let 000 require A, 011 require B and every other row permit either. Observing y suffices to choose one acceptable answer. So does observing z. No constant choice works. For reporting the full set of acceptable answers, all three coordinates are necessary.

On 131 domains every labelling admits a least view for the entire answer set. Only 20 guarantee one for the task of choosing a single acceptable answer. These are the eight singletons and twelve edges. [Proof and the 4,928 cases in Radik D1](CHOICES.md).

## Reproduce

For the new results run the following from this directory. Use Node 18+ and Lean 4.37.1 or 4.33.1. The [scope and logs](formal/README.md) distinguish theorems from enumeration.

~~~sh
node census.mjs
node orbits64.mjs
bash formal/check-all.sh
~~~

For the earlier calculations use Python 3.11+ with the standard library and Lean.

```sh
python3 -ISB replay.py
lean Range.lean
lean Margins.lean
lean HiddenBit.lean
lean OneBit.lean
```

The first command checks the calculations and the task grader. Each of the other four commands requires only Lean. The checked versions are [4.33.1](lean-4.33.1.txt) and [4.37.1](lean-4.37.1.txt). The sixteen printed declarations in the last three files, including Margins.full_unique_iff, OneBit.one_bit and HiddenBit.hidden_bit, report no axiom dependencies. Range.lean proves three further arithmetic statements. It reports propext, Classical.choice and Quot.sound. See the [4.33.1](range-lean-4.33.1.txt) and [4.37.1](range-lean-4.37.1.txt) transcripts. There is no mathlib dependency.

To inspect the tariff explorer separately, open the HTML file offline. An optional numerical and interface test, `python3 -ISB verify_tariff_ui.py`, also requires Node.js 18 or later.

For a construction challenge, give the solver only [instruction.md](task/instruction.md). Score a candidate by placing candidate.json in the working directory and running `python3 path/to/task/verify.py` without arguments. Read the JSON score. The answer file and score follow the interface of [ULAM.AI's Math RL Tasks](https://huggingface.co/datasets/ulamai/Math-RL-Tasks). This is an independent example. The reference witness and verifier are public, so the replay does not measure blind model performance. [Test results](task/QC.txt).

| Reproduction | Scope |
|---|---|
| [Original and dual](dual_check.py) · [output](dual-results.txt) | Enumerates actual subspaces and computes annihilators over the two-element field through dimension four. |
| [Fixed-dimension edits](repair_check.py) · [output](repair-results.txt) | Minimum change in the pair reports for 60,171 profiles through dimension ten. |
| [Choosing a question](select_pair.py) · [output](select-pair-results.txt) | All 15 fixed pairs of histograms on the promised 64 report triples and their 160 completions. |
| [Geometric bounds](range_check.py) · [output](range-results.txt) | All consistent margins in dimension units up to 12. Actual binary-field subspaces up to dimension four, plus the displayed constructions in dimensions six and twelve. |
| [Completions](overlap_check.py) · [output](overlap-results.txt) | Distinct and repeated rows, the 64 report triples, and direct checks on each partition of the three example domains. |
| [Full projections](faces_check.py) · [output](faces-results.txt) | Checks the graph criteria and the distance test on the binary cubes of dimensions two to four. |
| [Pair reports](bridge.py) · [output](bridge-results.txt) · [Radik](bridge-radik.txt) | 3,375 triples of nonempty relations. A separate 50,388 tables of mass 12. The optional comparison to the pinned Radik code is described in MARGINS.md. |
| [Answer rules](choices.py) · [output](choices-results.txt) | 65,535 labelled domains, all 28 pairs of distinct views. |
| [Relabellings](orbit.py) · [output](orbit-results.txt) | 72 labelled repairs form one orbit. Splitting that orbit between development and evaluation leaves a renaming shortcut. |
| [Least supports](least.py) · [output](least-results.txt) | Direct checks against the graph criterion. The cube totals are for all views. The four-field comparison is for one fixed pair. |
| [Original calculations](check.py) · [output](results.txt) | 2,504 nonconstant price cuts. Of these, 45 are decided by boxes alone, 2,264 by kg alone and 195 by either. Boolean transfer fails on 384 of 7,140 domain/view choices across 124 domains. |
| [Ordered pairs](crosscheck.py) · [Boolean matrices](verify_three.py) | Two- and three-key checks using separate representations. The 255 binary domains include those with a missing key. |
| [Cycle check](cycle_check.py) · [output](cycle-results.txt) | Direct comparison to the criterion on labelled domains with 2, 3 or 4 present keys and binary x,y. Representatives are weighted by the number of key relabellings. |
| [One-bit census](edit_census.py) · [output](edit-results.txt) | Different alphabet. Three keys, binary x, ternary y. The first size allowing a successful edit under the task conditions is eight rows. |
| [Lean](OneBit.lean) | The two edit proofs are specific to their finite domains. The natural-count theorem covers every total. The [general graph criterion](formal/lean/UF_Result.lean) is also proved in Lean. |

AI tools assisted with mathematical exploration, formalization, implementation and writing. The vector-space classification and the counting proofs are written arguments. The general path criterion and integer arithmetic have separate Lean proofs. Finite checks and the Lean statements have the scopes listed above. Scope, assumptions and reproducible checks are supplied for independent review.
