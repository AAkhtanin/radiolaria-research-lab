# Radiolaria Research Lab

This publication records earlier Radik research with Rattle and AnTT. Commit dates describe publication. The experiments concern research models. No released application is changed.

Use Python 3.11+ in a clean checkout to run `python3 -ISB verify.py`. This checks stored compiler evidence offline. A fresh compiler run requires additional local artifacts.

The series use a reference model (A), one intentional change (B) and a restoration (A2). Each B must fail at the specified condition. P2 fails in the proof layer despite all 13 answer exports being admitted.

See the [project license](LICENSE), the [Rattle notice](upstream/NOTICE) and its [license](upstream/LICENSE). Compiler objects are stored as lossless Base64 text.

## [P2](models/P2) · Reopen a case without emitting another command

Reopening must preserve the recorded facts. Changing one byte leaves every answer admitted. The proof of silence detects the extra command.

Admitted answers A / B / A2 · 13 / 13 / 13. Expected refusal `reopen-returns-clause-silent`.

## [P1](models/P1) · Keep posting authority unique across replays

A rollback permits a later attempt. A completed posting must not grant renewed authority for the same case. The finite bridge also checks 7,926 transitions.

Admitted answers A / B / A2 · 75 / 74 / 75. Expected refusal `same_body_replay-returns-clause-capacity`.

## [P3](models/P3) · Bind the accepted reply to its request

The first check protects the slot for a reply to the correct request. The controls distinguish admission of the wrong reply from a durable write.

Admitted answers A / B / A2 · 41 / 40 / 41. Expected refusal `validate_reply-returns-clause-binding`.

## [P4](models/P4) · Keep a status read free of new commands

An absent record does not show that no later posting can occur. The control emits an extra command on the absent branch.

Admitted answers A / B / A2 · 84 / 83 / 84. Expected refusal `read_status-returns-clause-command`.

## [R4](models/R4) · Require durable storage throughout a finite history

The history model connects the component results. The control confuses a checked reply with a stored one. The contract concerns a single modeled case.

Admitted answers A / B / A2 · 113 / 112 / 113. Expected refusal `receive-returns-clause-durable`.

## [R5](models/R5) · Preserve attribution when composing two cases

Swapping two valid reports preserves the aggregate yet closes the wrong case. The independent finite calculation finds 414 selected pairs with both assignments wrong.

Admitted answers A / B / A2 · 132 / 131 / 132. Expected refusal `assign-returns-clause-attribution`.

## [case](examples/case) · Reduce report attribution to two functions

This reduction isolates caller attribution. The totals stay unchanged when the reports switch places. The model assumes valid input reports.

Admitted answers A / B / A2 · 8 / 7 / 8. Expected refusal `assign-returns-clause-attribution`.

## [attempt](examples/attempt) · Identify the committing attempt after two rollbacks

One retained reply survives two rollbacks. The control picks an earlier attempt as the witness for the later write. This is a model of the sequence.

Admitted answers A / B / A2 · 9 / 8 / 9. Expected refusal `replay-returns-clause-origin`.
