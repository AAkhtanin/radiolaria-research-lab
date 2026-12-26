# Two correct calls, one wrong case closed

## Distributed recovery, composition and the limits of observation in Rattle and AnTT

**Andrii Akhtanin · Radiolaria**

A bank posts a refund. The buyer loses the reply. The bank has a record of the operation. The buyer still has an open case.

We took this recovery problem from Radik, our distributed runtime built on Radiolaria, and used Rattle and AnTT to explore two directions in the [Rattle research agenda](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md?plain=1#L82-L88) — scaling verification to distributed systems and making contracts understandable to engineers unfamiliar with AnTT.

The study produced six research models, two minimal examples, eight controlled implementation changes and a comparison with selected components of the running application.

[Interactive study](https://radiolaria.dev/understand/rattle-r6/) · [Source and proofs](https://github.com/AAkhtanin/radiolaria-research-lab) · [Experiment records](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/MILESTONES.md) · [Research appendix](https://radiolaria.dev/understand/rattle-r6/Research-Appendix.xml) · [Machine manifest](https://radiolaria.dev/understand/rattle-r6/Machine-Manifest.json)

## 1. Both calls are correct

Imagine two refund cases, Alpha and Beta.

Both replies have passed verification. Only Beta’s result has been saved locally. The caller receives the two reports in the correct order.

[Select “Swap the reports”](https://radiolaria.dev/understand/rattle-r6/#case).

| Assignment | Alpha | Beta | Closed cases |
|---|---|---|---:|
| Original | Pending | Closed | 1 |
| Swapped | Closed | Pending | 1 |

Both calls to `receive` still satisfy their contracts. The aggregate remains correct. The wrong case would close.

The caller, `assign`, knows which report belongs to which case. Its postcondition specifies the result for each case individually.

We reduced this part of our model to [two functions](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/case/minimal/src/lib.rt#L4-L26). The [full model](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/series/B/theorem.stderr) and the [reduction](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/case/evidence/B-theorem.stderr) both failed on the same clause.

`assign-returns-clause-attribution`

In a separate finite comparison of the larger model, [414 selected pairs](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/joint/results.json#L100-L105) retained the aggregate after the swap while both assignments were wrong. In 117 of those pairs, a spare copy was also assigned incorrectly.

These are constructed inputs. Their frequency in the experiment gives no estimate of their frequency in deployment.

## 2. What closure proves

In the single-operation model, we proved a property of every admissible finite history.

A closed case has a successful local save in its history. That save traces back through verification to a snapshot supported by a transmitted status query and a committed bank operation.

The [origin definitions](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R4/series/A/target/specs/Lib.antt#L516-L547) specify when each piece of evidence first appears and which later events preserve it.

The [inductive proof](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R4/series/A/target/specs/Lib.antt#L616-L625) carries these obligations through the permitted history.

The theorem establishes a condition for closure. Delivery and eventual closure remain separate questions.

## 3. What the buyer cannot learn

The same specification contains two reachable histories.

In both, a status query finds no original posting. The bank subsequently stages the refund. The deadline passes. The bank rolls back in one history and commits in the other.

| Bank outcome | Bank balance | Buyer’s six-field view | Posting count |
|---|---:|---|---:|
| Rollback | 276 | `(2,276,1,1,1,2)` | 0 |
| Commit | 410 | `(2,276,1,1,1,2)` | 1 |

The [theorem `unable`](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R4/series/A/target/specs/Lib.antt#L370-L392) rules out every function of this view that would correctly recover the posting count in both histories.

For this pair, the result extends beyond the current observation.

In profile 0, every finite continuation permitted from either state can also occur from the other. Both states remain unchanged. The permitted events include inspecting and reopening the case.

[Matching events and the lockstep proof](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R4/series/A/target/specs/Lib.antt#L394-L478)

For this observer, further computation on the same information cannot resolve the ambiguity. A successful recovery would require access to information or transitions outside the stated conditions.

## 4. Composition in both directions

The two-case model assumes disjoint resources.

We established two complementary results.

- [Projection](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/series/A/target/specs/Lib.antt#L898-L923). Every admissible joint prefix projects to a valid local history for each case. Each closure has a save in its own projection.
- [Construction](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/series/A/target/specs/Lib.antt#L945-L962). For any pair of valid local runs, `combine` constructs a joint run reaching their corresponding local states.

For fixed parameters, write $R_p$ and $R_q$ for the reachable local states and $J_{p,q}$ for the reachable pairs after [collecting the distributed components](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/series/A/target/specs/Lib.antt#L708-L729).

The two directions give the following reachability result.

$$
J_{p,q}=R_p\times R_q
$$

Projection establishes one inclusion. The constructive joint run establishes the reverse inclusion.

The equality concerns reachable states. Several event orders may reach the same pair. Shared balances and quotas require a different analysis.

The opening example illustrates an additional obligation. Even when local histories compose correctly, the caller still has to preserve the association between each report and its case.

## 5. One write, two possible sources for its check

In a controlled experiment with the Green M2.24 client, the test harness retained a reply outside the buyer’s store.

Two local updates matched a row and rolled back. The third attempt performed a fresh check and committed. The fourth found a closed case. The owner had posted once.

This revealed a recovery path missing from the original model. We [extended the transition rules](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/MILESTONES.md#what-changed-in-the-model).

A separate [sequential Rattle example](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/attempt/target/src/lib.rt#L26-L59) isolates the origin of the check used by the write.

We changed one byte in the caller.

```diff
     let pool = (b.1,c.1);
-    let used = pool.1;
+    let used = pool.0;
     let saved = finish((c.0,used,c.2,c.3),true,true);
```

Attempt 3 still checks the reply. The right case would still close once. The write would cite the check from attempt 2, whose transaction rolled back.

The [recorded diagnostic](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/attempt/evidence/B-theorem.stderr#L19-L23) identifies a current tag of 4 and a selected tag of 3.

Only `replay-returns-clause-origin` failed.

[Switch between the two implementations](https://radiolaria.dev/understand/rattle-r6/#attempt).

### Identical returns, different origins

Reading the two implementations gives a further result.

The four input tags are strictly increasing positive bytes.

| Input | Original selects the third tag | Changed selects the second tag |
|---|---:|---:|
| `(1,2,3,5)` | **3, correct** | 2, wrong |
| `(1,3,4,5)` | 4, correct | **3, wrong** |

Compare the two bold entries. They use different inputs and different implementations.

Both make exactly the same third call.

`finish((true,3,0,1),true,true)`

All four return records also agree.

| Attempt | Exit state | Matched | Reported tag |
|---|---|---|---:|
| 1 | `(true,0,0,1)` | true | 0 |
| 2 | `(true,0,0,1)` | true | 0 |
| 3 | `(true,0,1,1)` | true | 3 |
| 4 | `(true,0,1,1)` | false | 0 |

An observer given only these return records and the concrete arguments and result of the third call cannot distinguish the two histories.

The caller has the missing information. Its third input identifies the expected check.

### Exactly 251 shared outputs

In the original program, the third returned tag ranges from 3 through 254. In the modified program it ranges from 2 through 253.

For each integer $t$ between 3 and 253, compare

- original `replay(1, t−1, t, t+2)`
- modified `replay(1, t, t+1, t+2)`.

Both return tag $t$. The original caller expects $t$. The modified caller expects $t+1$.

The intersection contains exactly

$$
253-3+1=251
$$

distinct complete return values.

This is an analytical consequence of the published source. The recorded compiler experiment establishes the failure of the origin clause.

The example suggests a practical rule for contract design. Derive the expected tag independently from the caller’s input. Passing a stale tag twice, once as the selected value and once as its own expectation, would satisfy a local equality.

The study used upstream Rattle and AnTT at `3237c149`.

## 6. Eight deliberate changes

For each experiment we kept the contract fixed, changed one implementation and restored the original.

All eight originals passed. All eight deliberate changes were rejected at the intended obligation. All eight restorations passed.

The numbers below count admitted answer exports.

| Experiment | Deliberate change | Original → changed → restored | Diagnostic |
|---|---|---|---|
| P1 | Authorize a completed posting again | 75 → 74 → 75 | [capacity](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P1/series/B/theorem.stderr) |
| P2 | Emit a command on reopening | 13 → 13 → 13 | [silent](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P2/series/B/theorem.stderr) |
| P3 | Accept a reply for the wrong request | 41 → 40 → 41 | [binding](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P3/series/B/theorem.stderr) |
| P4 | Issue a command during a status lookup | 84 → 83 → 84 | [command](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P4/series/B/theorem.stderr) |
| R4 | Treat verification as a durable save | 113 → 112 → 113 | [durable](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R4/series/B/theorem.stderr) |
| R5 | Exchange reports between two cases | 132 → 131 → 132 | [attribution](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/R5/series/B/theorem.stderr) |
| CASE | Close the wrong case in the reduction | 8 → 7 → 8 | [attribution](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/case/evidence/B-theorem.stderr) |
| ATTEMPT | Cite a rolled-back attempt | 9 → 8 → 9 | [origin](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/attempt/evidence/B-theorem.stderr) |

[All eight source trees, patches, individual commits and experiment records](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/MILESTONES.md#follow-the-eight-experiments)

## 7. A rejection hidden behind 13 → 13 → 13

For question 2 in [Rattle #355](https://github.com/anthropics/rattle/issues/355), we have an implementation mutation where the theorem step failed while the number of admitted answer exports stayed unchanged.

In [P2](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P2/series/A/target/src/lib.rt#L29-L43), reopening a case must emit no command. On Rattle `3237c149` we [changed the command field from 0 to 1](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P2/intentional-error.patch), then restored it. The contract and proof stayed fixed.

| P2 | Original | Changed | Restored |
|---|---:|---:|---:|
| Admitted answer exports | 13 | 13 | 13 |
| Theorem step | Passed | Rejected | Passed |

The [diagnostic](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P2/series/B/theorem.stderr) identifies `reopen-returns-clause-silent` in the proof layer. The changed body requires `1 ≡ 0`. The [existing proof](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/models/P2/series/A/target/proofs/Lib.antt#L26-L27) supplies `1 ≡ 1`.

Under [rattle-coverage v0.4](https://github.com/saromanov/rattle-coverage/blob/eb5a3c8859250895d08643225a2c1e66e0428b06/SPECIFICATION.md#L62-L114), I would record the original outcome as `rejected`, point the mutant’s `artifact` to the diagnostic and omit `proof_followup`. We performed no separate follow-up check.

This gives a report reader a concrete regression case. The middle run must remain visibly rejected even when all three export counts agree.

## 8. A companion exercise for teaching composition

The [same-ticket rule in Rattle #356](https://github.com/anthropics/rattle/issues/356) provides a useful starting point for teaching the difference between checking a decision and using that decision in the right place.

A second exercise can build directly on the [published escalation function](https://github.com/asdat/rattle-agent-runtime/blob/v0.2.0/escalation/src/lib.rt).

Set the risk and threshold to 10. Consider tickets 17 and 23, with approval for ticket 17.

| Ticket | Approval | Expected result |
|---|---:|---|
| 17 | 17 | `(17,1)` |
| 23 | 17 | `(0,0)` |

Now let a caller exchange the two results after both calls have returned.

Each original call still satisfies its contract. The total number of grants remains one. A caller that associates results by position alone can attach the grant to the wrong request.

This is a proposed exercise derived from the source. We have not run it against the escalation example.

We encountered the same distinction in a refund recovery model. Both reports passed verification. Only one had been saved. A one-line swap in the caller preserved the aggregate and would have closed the wrong case.

[Try the swap](https://radiolaria.dev/understand/rattle-r6/#case) · [Two-function example](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/case/minimal/src/lib.rt) · [Compiler diagnostic](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/examples/case/evidence/B-theorem.stderr)

The useful teaching sequence is to let the reader predict the local results, preserve the aggregate, then introduce the caller’s per-request postcondition. That last step makes the missing guarantee visible.

## 9. A perfect score can hide lost information

In [Open Rattle discussion #456](https://github.com/openrattleorg/rattle/discussions/456), the distinction between `World` and `View` leads to an important review choice — inspecting the observation table or seeing what a caller can do when a missing bit is restored.

We found a case where both are useful, together with a third check on the available continuations.

In a finite observer derived from our refund recovery study, we varied one bit of information returned on each rejected presentation. All other observations stayed fixed.

[Restore the match bit, then flip “Tick 20 · Own”](https://radiolaria.dev/understand/rattle-r6/#bits).

At state 67, the caller expects request 9001. The case can no longer close. Three alternative replies remain relevant.

| Reply | Tick | Encoding 0101 | Encoding 0001 |
|---|---:|---|---|
| 9002, other | 20 | 0 | 0 |
| 9001, own | 20 | 1 | 0 |
| 9001, own | 60 | 1 | 1 |

Under `0001`, the two tick-20 replies become indistinguishable. The caller loses a concrete way of establishing that the owner posted.

Both encodings still score **8/8**.

A matching reply at tick 60 can still establish the posting. Its delivery is optional. The score preserves the existence of a successful continuation while losing a particular opportunity to learn the outcome.

Across all 16 binary encodings, four preserve the score. Exactly two preserve the original collections of possible-world sets in each of the three profiles.

[Observation table, derivation and graph evidence](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/finite/RETENTION.md)

For reviewing an observation function, we would put the table beside the theorem and include a concrete pair of continuations where changing one bit changes what the caller can establish. An aggregate score alone can conceal the difference.

This finite analysis is separate from our AnTT proofs.

## 10. What the running application added

Two earlier observations led to further experiments on Green M2.24 components.

### Two correct answers at one logical tick

The owner signed a receipt inside an uncommitted transaction.

A different connection returned `NOT_FOUND`. The transaction committed. Another read of the same request returned `CONFIRMED` at the same logical tick.

Both answers were correct for their respective snapshots.

Two experimental client variants closed the lookup on the first observation and lost the confirmation. A subsequent proposal retained the observation and allowed a timely confirmation to be bound separately to the original operation.

[Recorded experiment and application boundaries](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/EVIDENCE.md#one-logical-tick-two-observations)

### Two writers and one retained reply

Two calls checked the same reply against the same initial row. We paused the earlier call immediately before its conditional update.

| Later call | Earlier call on resumption |
|---|---|
| Matched the row and rolled back | Matched the row and committed |
| Matched the row and committed a change to the compared value | Matched zero rows and returned `terms_superseded` |

The earlier check remained usable in the first schedule. Always preferring the newest check would lose a successful recovery path.

[Recorded schedules](https://github.com/AAkhtanin/radiolaria-radik/blob/ca8bc506ed6e9c2734a7d3a867a99dd0dcc5c8d4/docs/public/rattle-r6/EVIDENCE.md#which-check-remained-live) · [Conditional update](https://github.com/AAkhtanin/radiolaria-radik/blob/00dfe1963f0b43af90467b33aebbb2e01491dbb9/source/green-m2.24/mac/Mac_client/candidate/app/home_terms.py#L27-L34)

The sequential ATTEMPT proof and these overlapping component schedules address different properties.

## 11. What we learned about verification

The experiments distinguish four obligations.

1. A case can close only on sufficient evidence.
2. A result must remain associated with the case that produced it.
3. A write must preserve the required relationship to its check.
4. The observer must retain enough information to establish the fact under review.

Each obligation has a different counterexample. Passing the aggregate, preserving a count or repeating a calculation can leave one of them unresolved.

Our next research direction concerns the information required to preserve these distinctions when decisions are distributed across independently implemented components.

## Scope and reproduction

The proofs concern specified models and permitted transitions. The finite analyses concern their stated graphs and observation functions.

The application comparison examined selected Green M2.24 Mac client components under controlled conditions. The original comparison recorded 100 matches, seven mismatches, 21 scope boundaries, two unrun checks and three unobserved outcomes.

Extending the original induction to the richer recovery model, establishing a general correspondence with the application and verifying concurrent storage behavior remain open.

The interactive study presents recorded outcomes. Offline inspection and compiler verification have different requirements. The strict replay checks the supplied Linux x86-64 compiler against the recorded SHA-256. The executable is outside the public archive.

[Reproduction instructions](https://github.com/AAkhtanin/radiolaria-research-lab/blob/2e92ffc607b4c96dea4b49e95605eb223021160e/REPRODUCE.md) · [Research archive](https://radiolaria.dev/understand/rattle-r6/Radik-Rattle-Research.zip) · [GitLab mirror](https://gitlab.com/radiolaria/research-lab)

Andrii Akhtanin<br>
Radiolaria

AI tools assisted with implementation, experiments, analysis and writing. This is independent research.
