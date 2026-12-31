# Radiolaria Research Lab

**[Mathematics 3.0 · Two successful checks can require disjoint laws](notes/observation-supports/)** · [One-page example](notes/observation-supports/Two-checks.pdf) · [Lean 4 proofs](notes/observation-supports/formal/README.md)

Cite this research note · Andrii Akhtanin (2026) · [B2SHARE DOI 10.23728/b2share.3nmw9-yef22](https://doi.org/10.23728/b2share.3nmw9-yef22) · [BibTeX](notes/observation-supports.bib)

## Rattle and AnTT

**[Field report — Two correct calls, one wrong case closed](FIELD-REPORT.md)** · [Interactive study](https://radiolaria.dev/understand/rattle-r6/#case)

Two cases reach the same desk. One report says “checked”, the other “saved”. Exactly one case should close. Swap the two reports and the total still looks right, but the wrong case closes.

Start with [the two functions](examples/case/minimal/src/lib.rt), [the one-line change](examples/case/intentional-error.patch) and [the compiler response](examples/case/evidence/B-theorem.stderr). The aggregate still passes. Attribution fails. In a [second example](examples/attempt/target/src/lib.rt) a retained reply survives two rollbacks. Which attempt justifies the eventual write?

This section collects the public evidence for the Radik experiments with Rattle and AnTT. The overview and the Green M2.24 comparison are preserved on [GitHub](https://github.com/AAkhtanin/radiolaria-radik/tree/b3476081ebdd37f828d91932563bd4bae4796095/docs/public/rattle-r6) and [GitLab](https://gitlab.com/radiolaria/radik/-/tree/2ac2fb7f9ba6f90efd6a72d921db515f60f1ddd2/docs/public/rattle-r6).

[Publication record and individual commits](MILESTONE.md) · [Contribution guide](CONTRIBUTING.md)

## Check a clean copy offline

Use Python 3.11 or later from the root of a fresh checkout. No package installation or network connection is required.

~~~sh
python3 -ISB verify.py
python3 -ISB check_controls.py
~~~

The first command checks the inventory, reads compiler evidence and runs five finite checks. The second changes copies in a temporary directory and checks six expected rejections and recoveries. See [Reproduction](REPRODUCE.md) for a fresh compiler run and its prerequisites.

## Reading the results

A is the reference model. B changes one line deliberately. A2 restores A. Each A and A2 passed. Each B was refused at the specified condition. The three numbers count admitted **answer** exports. The proof layer matters separately.

| Source | Property tested | A → B → A2 | Refusal in B |
|---|---|---|---|
| [Case](examples/case) | Each report goes to its own case | 8 → 7 → 8 | [attribution](examples/case/evidence/B-theorem.stderr) |
| [Attempt](examples/attempt) | The saved result names the committing attempt | 9 → 8 → 9 | [origin](examples/attempt/evidence/B-theorem.stderr) |
| [P1](models/P1) | A completed posting cannot be authorized again in the same case | 75 → 74 → 75 | [capacity](models/P1/series/B/theorem.stderr) |
| [P2](models/P2) | Reopening emits no new command | 13 → 13 → 13 | [silent, in proofs](models/P2/series/B/theorem.stderr) |
| [P3](models/P3) | An accepted reply belongs to the request | 41 → 40 → 41 | [binding](models/P3/series/B/theorem.stderr) |
| [P4](models/P4) | An absent status record grants no mandate to act | 84 → 83 → 84 | [command](models/P4/series/B/theorem.stderr) |
| [R4](models/R4) | Closure follows durable storage over a finite history | 113 → 112 → 113 | [durable](models/R4/series/B/theorem.stderr) |
| [R5](models/R5) | Composing two cases preserves report attribution | 132 → 131 → 132 | [attribution](models/R5/series/B/theorem.stderr) |

The [joint calculation](models/R5/joint/verify.py) reproduces 414 selected pairs with the same aggregate and both assignments wrong after a swap. This is a count of constructed inputs. It cannot estimate how often such events occur in operation.

## Scope

These contracts concern research models with specified inputs and transitions. R4 uses induction on finite histories in the model. R5 studies two modeled cases. The exercises do not establish correctness of the entire Green application, its deployment, network or database. B is an experimental change. This repository contains no change to the released application.

This is independent Radiolaria research. No endorsement by Anthropic is implied. The [project license](LICENSE) accompanies the Radik material. See the upstream Rattle [license](upstream/LICENSE) and [notice](upstream/NOTICE) for attribution. No compiler, runtime image or dependency checkout is included.
