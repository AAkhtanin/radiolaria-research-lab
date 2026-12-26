# P1 · Design for checking a single posting

**Historical status — OPEN.** This preparatory study contains local lemmas and a Python calculation. The native P2 target and M1 series were unchanged. This stage did not check AnTT proofs or prove a property over arbitrary histories.

## Obligation and assumptions

For a single full refund, key k pairs the owner's durable ledger instance with the original debit. No other account movements occur in this profile. N counts successful commits for k, including any erroneous overwrite of an existing entry. B is the committed owner balance in whole test euros. We require 0 ≤ N ≤ 1 and B = 276 + 134N. Counting rows in the current snapshot alone cannot tell us how many effects occurred.

The owner needs one serializable decision region. The model allows one transaction at a time. The staging guard and the update to N belong to the same region. Successful commits, rollbacks and unchanged state on other events must correspond to the owner's underlying operations. Independently writable replicas and restoration of earlier snapshots require separate assumptions. Other account movements would need an extra balance term. Partial refunds would require a different key and a bound on the total amount.

## Strengthening the invariant

Let t be the R1 bank transaction stage. A dash means idle, r means a packet has arrived and w means approved and staged before commit. The integer indicator J = [t = w] tracks staging. It creates no posting or hold on funds.

~~~
InitOwner = (N,B,t) = (0,276,-)
InvOwner  = N ≥ 0  ∧  N + J ≤ 1  ∧  B = 276 + 134·N
ΔN = [label = bank_commit]
ΔB = 134·ΔN
~~~

Substitution proves the base case. N ≤ 1 alone would admit (1,410,w), from which the original commit step would yield (2,544,-). The stronger invariant excludes this input. The check covers every way to enter or leave w. State generation and selection do not rely on `posts ≤ out ≤ issued ≤ 1`.

| Label | Projected guard | Change | Why InvOwner holds |
|---|---|---|---|
| deliver_credit | t=- | t′=r | J remains zero |
| validation_denied | t=r | t′=- | N and B stay fixed, J=0 |
| bank_refuses | t=r and N=0 | t′=- | No posting occurs |
| same_body_replay | t=r and N>0 | t′=- | No second posting occurs |
| bank_approves_and_stages | t=r and N=0 | t′=w | N+J becomes 1, B remains 276 |
| rollback | t=w | t′=- | J decreases, N and B stay fixed |
| bank_commit | t=w | t′=-, N′=N+1, B′=B+134 | J=1 implies N=0 under InvOwner. The unit moves from J to N and B becomes 410 |
| Any other R1 label | Enabled by the source | Triple unchanged | The projection stays fixed |

The projection omits exact queue and timing constraints. Some abstract continuations may therefore be absent from R1. For instance, replay depends on delivery time. The full test checks required branches on actual R1 inputs. InvOwner implies the local goal because J ≥ 0. A claim over all histories also needs correspondence between the counter and every real commit, plus induction on history length.

## Independent Python check

The [plan](plan.json) specifies expectations and control inputs. The [checker](check.py) pins it and the [R1 source](../reference/graph.py) by SHA-256. Its traversal uses the event generator, state types and policies, without calling the earlier `check` or `walk`. A second model computes the owner projection to closure from the initial triple, with no bound on N or depth. It discovers five triples before comparing them with expectations. All nine edges that change the triple occur in each profile. Other labels must preserve the triple exactly. Comparing required outgoing labels also detects a missing successful commit.

| Profile | Edges | bank_commit | Commits at phase > 0 | rollback | same_body_replay |
|---|---:|---:|---:|---:|---:|
| single | 2,166 | 44 | 30 | 44 | 13 |
| duplicate | 3,605 | 64 | 44 | 64 | 21 |
| ordinal | 2,155 | 44 | 30 | 44 | 13 |
| Total | 7,926 | 152 | 104 | 152 | 47 |

The 152 commits count possible edges across states and profiles. Each history admits at most one. In R1, a staged transaction may cross pickup and deadline after its last check and before commit. Requiring phase 0 at commit would remove 104 valid edges. This timing rule is specific to the model.

The checker follows five traces from the initial state in each profile. A replay after commit leaves N=1 and B=410. After rollback, a second delivery permits the first commit. Rejecting all second deliveries would remove a valid continuation.

The [results](results.json) record trace states, label counts and rejection reasons. Each profile rejects all ten changes and accepts the original step before and after each one. Controls cover an invalid initial state, repeated staging, a missing commit, empty and double commits, the wrong amount, retaining w, posting on rollback or replay, and erasing a previous effect. Resetting N and B together passes the balance equation but fails the ΔN check.

### Two operation IDs for one debit

One R1 World has no second operation ID. A separate example uses two requests with the same ledger and debit but distinct IDs. Grouping by k allows one commit. Grouping by operation ID alone allows two. Whether this pair can occur in the application remains open. The original study identified `freight_refund.py` lines 85–88 and 126–166 for debit uniqueness and the transaction, and `operation_record.py` line 39 for message matching in the R1 snapshot. It did not check signatures, submit another ID or run SQLite.

## Reproduce

From the repository root with Python 3.11+ and the standard library, run

~~~sh
python3 -ISB models/P1/refinement/p1/check.py
~~~

The historical proposal for a later native check used a pure transition over (N,B,t), an external enabled-event label, the lemmas InitOwner, PreserveOwner, CountDelta and BalanceDelta, and witnesses for commit and rollback. Machine ranges matter. For a valid commit, 1 fits in u8 and 410 in u16. One proposed negative control reset N to zero and B to 276 on `same_body_replay`, separating lost history from a failed balance equation. That proposal was outside M1.
