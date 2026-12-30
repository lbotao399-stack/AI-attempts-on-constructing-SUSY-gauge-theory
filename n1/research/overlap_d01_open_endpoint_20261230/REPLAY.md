# Checking the open transporter and the Haar constants

[Entry](SeaEndpoint/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_coordinate_budget_20261230/REPLAY.md)

The direct input is the [coordinate estimate](../overlap_d01_coordinate_budget_20261230/README.md) at `3becd85c1d700a0dc796d8ba34d41f4c2f832845`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_open_endpoint_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/endpoint-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/endpoint-build" --out "$PWD/endpoint-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 24 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaEndpoint/NAME.olean SeaEndpoint/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the eight previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of eight cache roots for sea rows, rotations, geometry, widths, height spectators, partial observation, open transports and coordinate budgets, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new.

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
| Coordinate budgets | 20 | 82 |
| New endpoint development | 24 | 92 |
| Complete project closure | 291 | 1641 |

The 92 locally queried names are 74 theorems and 18 definitions or abbreviations. A fresh import of `SeaEndpoint.Result` repeated all 92 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
20772fdd30e481f65cd655c3393cce6ae3d2a2b65688de3b19aae6676afc8728  SHA256SUMS
3d9c097018e4137917d39d80146ec85a579b82f87cc489dcf2c5a6553794ea82  verify.py
0bc5a0ead4d22f5c2d2b675c3d514e43a137a596cb233820c2141d11707b47d7  parent objects.tsv
ffdca7774143e84d15238dcb4f14915807b0026faae647d980a627a95104a819  objects.tsv
291931e5e99789491e7d08e8d2a25b9bf14917037524407da413908ba7dfa4f8  Audit.lean
a4ea9d9f3c2c3a9c99e43e059fb36ec01337bc5e81afbaf21d34fdc04e23d2f2  Audit.log
```
