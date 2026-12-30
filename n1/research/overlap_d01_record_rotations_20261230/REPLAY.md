# Checking the open-path and binary record results

[Entry](SeaFrames/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_partial_observation_20261230/REPLAY.md)

The direct input is the [finite record development](../overlap_d01_partial_observation_20261230/README.md) at `837718e6ef50a7a013edfdfec1022292d9f6dcbb`. Parent verifiers and their source locks are pinned recursively. The additional factorization theorem is imported from `Mathlib.MeasureTheory.Function.FactorsThrough`.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_record_rotations_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/rotations-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/rotations-build" --out "$PWD/rotations-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 32 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaFrames/NAME.olean SeaFrames/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the six previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of six cache roots for sea rows, rotations, geometry, widths, height spectators and partial observation, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new.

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
| Partial observation | 29 | 137 |
| New rotation development | 32 | 123 |
| Complete project closure | 247 | 1467 |

The 123 locally queried names are 101 theorems and 22 definitions. A fresh import of `SeaFrames.Result` repeated all 123 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
b2dcefbd849c6f6593580b5244b9ac29185d335d9bb7471be80e7a4911e0db8f  SHA256SUMS
5db97a75c7c292be5836a6f7cbc1fa4c7cc4c13129e81511f8959f9664c55d4f  verify.py
ecc5b9c4780b52ad7fd1b31b634b7b0aa864f8f143b0af9b16d883a8d46b2513  parent objects.tsv
259a9c678204ca4d20c5d03cff2d38b5730e733f9e1049f33475c640716ed229  objects.tsv
44276812019b77c7a187f64dced33612103f6a1060cfd9d726c0c56e6ce281c0  Audit.lean
086366c732992b9585bfd24a9b750acc8a127f4e8d4c71e823db310666331905  Audit.log
```
