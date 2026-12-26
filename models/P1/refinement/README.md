# P1 · What 7,926 R1 transitions establish

This finite model covers one full refund of one debit at one owner. The owner makes decisions and commits them serially. There are no unrelated account movements. The initial balance is 276 and the refund is 134 in test units.

## From events to states

The [R1 graph](reference/graph.py) and [earlier P1 design](p1/README.md) supply the baseline. The historical labels `OPEN` and `NOT_RUN` describe that design stage. The [refinement check](verify.py) verifies the input hashes and repeats the earlier calculation. It extracts transitions for all three profiles directly from the R1 generator, with no depth limit, P1 prefilter or calls to the original `check` and `walk` functions.

The counter treats vertices as opaque keys. Starting at zero, C increases by one only on a `bank_commit` edge. Every incoming edge, including a return to a known vertex or a self-loop, must agree with the value already assigned to its destination. C is independent of the `posts` and `posted` fields. This checks the equations on every edge, including those outside the traversal tree.

The checker then reads N from `posts`, balance B from `posted`, and sets J to one exactly in stage `w`. At the idle initial state, C = N = J = 0 and B = 276. On every edge it checks N = C, N ≥ 0, N + J ≤ 1, B = 276 + 134N and the exact changes in each quantity. It also checks the complete set of enabled owner events at each reachable state. Removing a valid continuation is detectable even if all remaining branches have correct arithmetic.

| Profile | Inputs | Transitions | Commits in phases 0 / 1 / 2 | Replays |
|---|---:|---:|---:|---:|
| single | 305 | 2,166 | 14 / 14 / 16 | 13 |
| duplicate | 463 | 3,605 | 20 / 20 / 24 | 21 |
| ordinal | 305 | 2,155 | 14 / 14 / 16 | 13 |
| Total | 1,073 | 7,926 | 48 / 48 / 56 | 47 |

Counting each distinct (input, label, output) triple once across profiles leaves 3,616 edges, including 64 commits. C never exceeds one along a history. Across profiles there are 152 possible commit edges and 152 rollback edges. On 104 commit edges the phase has changed since approval. Requiring phase 0 at commit would remove all 104.

## Two outcomes of a second delivery

The [results](results.json) include six traces reproduced in all three profiles. In `replay`, one send produces two packet copies. After the first commit, receiving the second copy gives N = C = 1, B = 410 and tx = r in phase 0. The normal replay returns to idle. Entering w instead preserves N, C and the balance but violates exactly one invariant clause, N + J ≤ 1, because 1 + 1 = 2. The separate R1 stage check also distinguishes the two outcomes.

In `retry_after_rollback`, the first staged transaction rolls back. C = N = J = 0 and B = 276. The surviving copy can legitimately produce the first successful commit. Rejecting every second delivery would lose this path.

The checker exercises 11 kinds of changes in 699 cases, including 47 repeated approvals, 104 missing late commits and 104 extra late approvals. Each case checks the specific reason for rejection and accepts the original both before and after the change. It also replays 30 earlier controls. Counts include cases repeated across profiles.

These results cover the finite graph only. They do not establish R4 induction over arbitrary histories, the behavior of running Green, partial refunds or the absence of competing owners in a deployed system.

## Comparing the graph with Rattle source

The [source comparison](bridge.py) reads `lib.rt` and the definition of `j` from A, B and restored A′ (directory `A2`). Rattle orders the Owner fields as N, B, tx, C. Transaction codes 0, 1 and 2 mean idle, received and approved. The parser evaluates conditions, tuples and integer expressions in the specific language subset used here. This check is independent of compilation and AnTT proof checking.

For each variant, the comparison matches enabled functions to graph events at all 1,073 inputs, checking initial values, field ranges, outputs and postconditions across 7,926 transitions. Nine classes change the owner projection. Five more preserve one of five owner states through `other`. The [table](bridge.json) records all 14 classes. A and A′ match the graph throughout. B differs on all 47 `same_body_replay` transitions, respectively 13, 21 and 13 across the profiles. Each violates only `capacity`.

For a reachable replay input with N = C = 1, B = 410 and phase 0, the checker tries all 256 output stage codes with N, B and C fixed. Only 0 is valid. Code 1 fails `consumed`, code 2 fails `capacity`, and the other 253 fail `range`. This isolates N + J ≤ 1 as the reason for rejecting code 2.

## Reproduce

From the repository root, use Python 3.11+ and its standard library. No network is required. The first command is optional because the second repeats the earlier calculation.

~~~sh
python3 -ISB models/P1/refinement/p1/check.py
python3 -ISB models/P1/refinement/verify.py
python3 -ISB models/P1/refinement/bridge.py
~~~

By default, each checker compares the recomputed report byte for byte with its saved file. The last two commands accept `--report` to print the full JSON.
