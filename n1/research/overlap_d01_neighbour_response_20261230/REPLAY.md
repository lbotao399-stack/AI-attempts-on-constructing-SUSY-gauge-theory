# Checking the adjacent gauge contraction

[Entry](SeaHopping/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_open_endpoint_20261230/REPLAY.md)

The direct input is the [open endpoint theorem](../overlap_d01_open_endpoint_20261230/README.md) at `259aab2d2465a3979dbeee387f2efa62e2d365ed`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_neighbour_response_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/neighbour-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/neighbour-build" --out "$PWD/neighbour-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Reuse a completed parent build

If you already have an intact 291-module build from the parent verifier, use it read-only. For example, given the parent build directory `endpoint-build` in the working directory, the following command compiles the 39 new modules and imports their entry. Supply the same Lean environment on both runs.

```sh
p=n1/research/overlap_d01_neighbour_response_20261230
parent="$PWD/endpoint-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/neighbour-only"
```

The parent receipt is the one produced by your own trusted run. The verifier checks the upstream source bytes against the repository, their hashes and the object and report hashes before starting a new module. A recorded import of `neighbour-only` needs the same `--cache` and `--receipt`. You can also give several caches with disjoint namespaces and the joint parent receipt.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 39 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaHopping/NAME.olean SeaHopping/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the nine previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of nine cache roots for sea rows, rotations, geometry, widths, height spectators, partial observation, open transports, coordinate budgets and the endpoint package, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new. The first recorded import is in `audit01`. A second run in `audit02` after adding incremental compilation support to the verifier produced exactly the same three output digests.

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
| Open endpoint theorem | 24 | 92 |
| New nearest-neighbour development | 39 | 164 |
| Complete project closure | 330 | 1805 |

The 164 locally queried names are 138 theorems and 26 definitions or abbreviations. A fresh import of `SeaHopping.Result` repeated all 164 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

A separate small two-module Lean test exercised incremental compilation with a read-only parent. The parent files stayed byte-identical. Perturbing each of the three parent digests separately stopped the run before child compilation. A duplicate namespace was also rejected. The real 39-module package used the recorded import above.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
0f0502ca87c93a2d6ebb9eab346babc071c804964ac23fbc38795daf30361d6c  SHA256SUMS
ca6c9b743fe4e02d5d491e19648badad9c715ace3113cf628bc3f41c1ac17788  verify.py
ffdca7774143e84d15238dcb4f14915807b0026faae647d980a627a95104a819  parent objects.tsv
1d7f8ff3e13c93aadff17068daf802bafc3867feaf5395c6cede8aaee8277d12  objects.tsv
704a560a5087dc33d2d0f731be44ff48b698eae6e1be0ccc19815943c82cb3dd  Audit.lean
4e933b1c3a0df40b9635ee1a8c4ca9e65351e3b58cfd5c9633f218518ea6a609  Audit.log
```
