# Lean 4 proofs and exact scope

[Research note](../README.md) · [Mathematical proof](../PROOF.md) · [Global theorem](../LEAST.md) · [Type checks](lean/UF_Accept.lean)

The proof of the finite support criterion uses Lean 4 with Init and local modules. The only foundational axioms in the final theorem's dependency report are propext, Classical.choice and Quot.sound. There is no assumption of either bridge, a separately verified algorithm or a condition on the input graph. The transcripts are from macOS arm64.

## Reproduce

Run the following from this directory with Lean 4.37.1 or 4.33.1 on PATH. For a non-default installation set LEAN_BIN to the absolute path to its lean executable. Bash and a SHA-256 command are used for the build. No downloads or mathlib are required.

```sh
bash check-all.sh
```

For just the general graph theorem, use `bash verify.sh final`. The separate base mode only checks the foundation. [BASE.sha256](BASE.sha256) pins the eight files frozen before the two bridge proofs, including the final acceptance types. The enclosing research archive gives a digest for every source. Compile local imports before opening dependent files in isolation.

| Result | What the kernel checks |
|---|---|
| [UF.positive_iff](lean/UF_Geometry.lean) | The pointwise positive implication is equivalent to connected key fibres. |
| [UF.cycle_iff_closed](lean/UF_Cycle.lean) | Every induced cycle lies in one slice iff closure in all slices implies global closure for every symmetric marking of graph edges. |
| [UF.row_bridge](lean/UF_Rows.lean) | Equivalence joins on full rows correspond to propagation of marks in full contexts. The fixed axis is carried through the entire path. |
| [UF.mark_bridge](lean/UF_Marks.lean) | Propagation from the two local axes to all contexts is equivalent to connected overlaps and the induced-cycle condition. |
| [UF.negative_iff, UF.pair_iff, UF.least_iff](lean/UF_Result.lean) | Both directions of the nonpositive implication criterion, the two-view path criterion and the global least-support criterion. The [expanded declarations](lean/UF_Accept.lean) type-check independently of the abbreviations in the final statements. |
| [UF.Example](lean/Example.lean) | On the integer clock some path has no least support on rows 00,11. Changing one cell gives 00,10, where every admissible path has one. |
| [RangeBounds](RangeBounds.lean) and [Planes](Planes.lean) | Integer arithmetic of axis and plane multiplicities, rectangle, slices, uniqueness, variation and exactly how adding or removing planes changes the defect. |
| [Dual](Dual.lean) | Separate and joint numerical tests, L1 count difference, equality in the dimension bound and the two disjoint four-dimensional witnesses. Logs for [4.33.1](Dual-4.33.1.txt) and [4.37.1](Dual-4.37.1.txt). |
| [EightRowQueries](Queries.lean) | Exact completions of one set of reported counts, distinct versus repeated rows, and all single-row queries isolating D₀ under each convention. |

The [table](lean/UF_Model.lean) is a finite nonempty set of distinct full rows with a finite set of column indices. Values may have arbitrary type. A view is any predicate on fields. Complements are always relative to the full field type. Unused key values are isolated. The [clock](lean/UF_Time.lean) is any linear order with zero and no endpoints. Paths have finite range, are monotone by inclusion, attain both extremal relations, and are constant on some (s,t] at each t. At t=0 the nonpositive equation applies. [UF.fullSupport](lean/UF_Model.lean) shows that every such path has a support. There is no separate Mathlib real-number instantiation. The criterion is a theorem about this finite-table variation of Definition 3.2.

The annihilator interpretation, total variation formula for normalised laws, vector-space decomposition, the real probability interpretation, counting formulas and the 64-report question-selection rule have written arguments. The arithmetic modules do not prove the whole geometric classification. The named query theorem distinguishes the counts D₀ from D₁ and D₂. The separate graph argument and direct finite check identify the corresponding transfer verdicts.

| Lean | Graph, final audit and example | Block arithmetic | Plane shift | Eight records |
|---|---|---|---|---|
| 4.37.1 | [log](graph-4.37.1.txt) | [log](range-4.37.1.txt) | [log](Planes-4.37.1.txt) | [log](Queries-4.37.1.txt) |
| 4.33.1 | [log](graph-4.33.1.txt) | [log](range-4.33.1.txt) | [log](Planes-4.33.1.txt) | [log](Queries-4.33.1.txt) |
