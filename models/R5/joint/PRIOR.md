# R5 · Hypotheses before constructing the finite experiment

These were the initial predictions and planned checks. Figures below describe expectations at that stage.

- Search independently from the two initial states for both configurations. Reproduce the specified `single` pair separately. The main control requires two valid local inputs, unchanged local records K and credits N, and the same total number of closures, while S ↔ K fails for each receiver. Expect 414 matches in the selected class and 117 with a copy Q.
- Test whether the aggregate can remain constant across unequal phases and profiles. When swapping only the `validate_reply` and `save_commit` reports, equal copy counts should be necessary and sufficient to preserve their sum. Unequal remaining counts could shift the total in either direction.
- Test whether a remaining copy permits recovery after losing H. It should help if saved before expiry. After expiry, a retained H and a remaining copy may permit different continuations. Look for further loss with mixed profiles.
- Partition all owner, initiator, transport and clock fields independently. Check that the domains are complete and the outputs agree on all three R4 graphs. Define hidden steps relative to a particular observer. A hidden `bank_commit` still affects the owner.
- Use separate resource spaces. In the independent product, expect all state pairs to be reachable. With fixed inputs and delivery, the two orders should commute on protected fields and local logs. No commutation of a single global chronology is assumed. With a strictly shared clock, reachability depends on the phase.
- Check useful continuations and controls separately for all nine profile pairs. The study excludes claims about a real scheduler, unsigned data, payments or running Green.
