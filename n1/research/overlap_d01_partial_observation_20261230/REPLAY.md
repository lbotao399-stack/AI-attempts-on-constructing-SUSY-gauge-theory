# Checking the finite record results

[Entry](SeaRecords/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_height_spectators_20261230/REPLAY.md)

The direct input is the height spectator development of [PR 1985](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1985). The 186 upstream Lean files used in this build agree between source snapshot `3d1109b3c872d4017a68e4c477f401e14b303a18` and integration base `27d3b5c0c45325b3ccf58a9cf1caa08c37984a04`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_partial_observation_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/records-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/records-build" --out "$PWD/records-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 29 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaRecords/NAME.olean SeaRecords/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the five previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of five cache roots for sea rows, rotations, geometry, widths and height spectators, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

| Input | Project modules | Axiom reports |
| --- | ---: | ---: |
| Native prerequisites and previous positive-sea packages through widths | 166 | 1110 |
| Height spectator tests | 20 | 97 |
| New finite record development | 29 | 137 |
| Complete project closure | 215 | 1344 |

The 137 locally queried names are 113 theorems and 24 definitions. A fresh import of `SeaRecords.Result` repeated all 137 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
fa8dddd3f07369b81d36d2b95cb08726bc05fa57c60404feca759df9afe47bb8  SHA256SUMS
d2972feea424c89bd3b2591db4c2e59319bf0aeca78e4e3f711bd5583e6a6a1c  verify.py
217687754285a574345f3783d943573899d68a59fda3368eaa0bc14c0c858b8c  parent objects.tsv
ecc5b9c4780b52ad7fd1b31b634b7b0aa864f8f143b0af9b16d883a8d46b2513  objects.tsv
79413fbbd739dadf0d8f3c084ee135e9d61a19944a650e7c0b98412cf3b92ca0  Audit.lean
378ea34379b6efdcf76d8d5ecbbfd976382deb50f8bff4acfb4abd767877ea9b  Audit.log
```
