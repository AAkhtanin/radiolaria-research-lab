# Reproducing the experiments

## Two distinct checks

The offline reader in [verify.py](verify.py) verifies the exact checkout inventory excluding Git metadata and the checksum list itself. It parses selected checked AnTT objects, compares exported names, counts and kernel markers, checks the specific refusal, skipped caller and library, and compares A with A2. It reruns the five finite calculations distributed here. It does not execute the AnTT kernel. Anchor the checkout to a trusted commit when using SHA256SUMS.

For a compiler replay, use the commands below. The exact comparison was tested with the same Linux compiler on one Mac through Docker, with network access disabled for each container. A separately built compiler, another host and the complete Bazel build remain untested in this replay.

## Required for a compiler replay

* Git, Python 3.11+ and a trusted local Rattle checkout at commit `3237c1496bb7566637d2bacf51c67d8c984d4e56` with tree `9493ee9075eac51400db09d3dbdb5c37357a0a0f`. Its root contains rattle, antt and x86-model. Preserve source bytes.
* A trusted Linux x86-64 compiler executable for that checkout. The recorded SHA-256 is `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0`. The attempt driver, model runner and strict comparison require this exact binary. A new build from the same revision may have different bytes. Without this artifact use the offline check or run the small case separately and report the compiler identity with any results.
* An executable workspace with several GiB free outside both repositories. Each output directory must be new. Use an ordinary user. Run in a compatible Linux environment or pass a local Docker image ID that can run this executable. The image needs the runtime libraries for the ELF. Image identifiers in the reports describe local images.

## Direct run

Set CHECKOUT and COMPILER to absolute paths. Start in the public lab root. The first two commands after creating RUN independently prepare logic and core. The third reuses the first preparation.

~~~sh
set -eu
RUN="$(mktemp -d)"
python3 -ISB examples/case/reproduce.py "$CHECKOUT" "$COMPILER" "$RUN/case"
python3 -ISB examples/attempt/reproduce.py "$CHECKOUT" "$COMPILER" "$RUN/attempt"
python3 -ISB run_models.py "$RUN/case" "$RUN/models"
python3 -ISB verify.py --examples "$RUN" --models "$RUN/models"
~~~

## Docker variant

Set IMAGE_ID to the full local image ID including the sha256 prefix. Use a new RUN under a path shared with Docker. The drivers use local images only. The model runner mounts each phase at its final destination. An earlier trial on macOS stopped while moving a mounted directory. That trial is excluded from the results.

~~~sh
set -eu
RUN="$(mktemp -d)"
python3 -ISB examples/case/reproduce.py "$CHECKOUT" "$COMPILER" "$RUN/case" --docker "$IMAGE_ID"
python3 -ISB examples/attempt/reproduce.py "$CHECKOUT" "$COMPILER" "$RUN/attempt" --docker "$IMAGE_ID"
python3 -ISB run_models.py "$RUN/case" "$RUN/models" --docker "$IMAGE_ID"
python3 -ISB verify.py --examples "$RUN" --models "$RUN/models"
~~~

To replay just one large model add `--only R5` to the model runner and verifier. The case preparation is still required. Omit the attempt run and the verifier's `--examples` argument if you only want to compare the large model. Offline checks always cover all eight series.

## Contents and provenance

All public files use UTF-8. The 102 selected compiler objects are stored as lossless Base64 text with the suffix .oantt.b64. The reader decodes each object in memory before comparing its original byte count, SHA-256 and AnTT fields. The compiler output inventories refer to the original binary bytes. To extract one object outside the checkout, for example, use the following command.

~~~sh
python3 -ISB -m base64 -d examples/case/evidence/A/answers.oantt.b64 > "$RUN/case-A-answers.oantt"
~~~

The early P1 notes and R5 pre-registration are English renderings of the original lab notes. The P1 graph description and document reference are translated too. The public copies use updated document names and digests. The model transitions, finite results and compiler inputs are unchanged.

* The two reductions include their own drivers, target, patch, report, output inventories, B diagnostic and selected original compiler objects. A and A2 each have 34 recorded output files and B has 30 per reduction.
* Each large model has three source trees, a patch, a diagnostic for B and three records of the input and theorem cache. The headers directories contain complete selected .oantt files. R5 has split answers. P2 preserves command digests from the original experiment. Its B source is reconstructed from the recorded one-byte change and checked against the recorded input hashes.
* For the six large models the fresh comparison checks all 921 theorem cache entries by name, size and SHA-256. It checks the B diagnostic byte for byte after one path change for P2 from tests/programs/radik_p2/proofs/Lib.antt to target/proofs/Lib.antt at line 27, column 34. A theorem exit of 1 alone is insufficient. The refused condition must match.
* The original reports retain original timings. Machine-specific logs, intermediate builds and private data are excluded. The replay uses direct compiler calls. Its 70 invocations consist of 11 per small example and 8 per large model.
* The earlier [P1 finite work](models/P1/refinement/README.md) and [R5 pre-registration](models/R5/joint/PRIOR.md) describe the state at their respective dates. The series directories contain the later compiler evidence.
