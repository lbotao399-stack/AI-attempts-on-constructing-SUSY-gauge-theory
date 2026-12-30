# Checking the coordinate budget and strict separation

[Entry](SeaFloor/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_record_rotations_20261230/REPLAY.md)

The direct input is the [open transport development](../overlap_d01_record_rotations_20261230/README.md) at `dc72e682fa6080217814523dc73385b7131705d7`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_coordinate_budget_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/floor-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/floor-build" --out "$PWD/floor-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 20 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaFloor/NAME.olean SeaFloor/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the seven previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of seven cache roots for sea rows, rotations, geometry, widths, height spectators, partial observation and open transports, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new.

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
| Open transport and rotation | 32 | 123 |
| New coordinate development | 20 | 82 |
| Complete project closure | 267 | 1549 |

The 82 locally queried names are 70 theorems and 12 definitions. A fresh import of `SeaFloor.Result` repeated all 82 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
6b9fde94e4917a641593419d35d6bf62912482acf80d036b40182765304fc2ba  SHA256SUMS
ed6136f6b5779d05f32a115dafbd3a63f397736903e166c558c4368b5d2a4d86  verify.py
259a9c678204ca4d20c5d03cff2d38b5730e733f9e1049f33475c640716ed229  parent objects.tsv
0bc5a0ead4d22f5c2d2b675c3d514e43a137a596cb233820c2141d11707b47d7  objects.tsv
68cf3e54507c00cfc34588e73f85b43daa84bad74940e541663f6d2f777389c1  Audit.lean
8ce8cba2227579f5e116abe02d978def2324a797a93eccb377e9b00ed265d025  Audit.log
```
