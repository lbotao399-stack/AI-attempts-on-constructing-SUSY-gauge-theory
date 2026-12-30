# Checking the prescribed lattice probes

[Entry](SeaTranslations/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_neighbour_response_20261230/REPLAY.md)

The direct input is the [neighbour response theorem](../overlap_d01_neighbour_response_20261230/README.md) at `9fe1613f3c75b9c4ca94fae63d93731e55200868`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_sea_translations_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/symmetry-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/symmetry-build" --out "$PWD/symmetry-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Reuse a completed parent build

If you already have an intact 330-module build from the parent verifier, use it read-only. For example, given the parent build directory `neighbour-build` in the working directory, the following command compiles the 44 new modules and imports their entry. Supply the same Lean environment on both runs.

```sh
p=n1/research/overlap_d01_sea_translations_20261231
parent="$PWD/neighbour-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/symmetry-only"
```

The parent receipt is the one produced by your own trusted run. The verifier checks the upstream source bytes against the repository, their hashes and the object and report hashes before starting a new module. A recorded import of `symmetry-only` needs the same `--cache` and `--receipt`. You can also give several caches with disjoint namespaces and the joint parent receipt.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 44 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaTranslations/NAME.olean SeaTranslations/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the ten previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of ten cache roots for sea rows, rotations, geometry, widths, height spectators, partial observation, open transports, coordinate budgets, endpoint tests and adjacent responses, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new. The recorded joint import is in `audit01`.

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
| Nearest-neighbour development | 39 | 164 |
| New symmetry and uniformity theorems | 44 | 178 |
| Complete project closure | 374 | 1983 |

The 178 locally queried names are 140 theorems, 35 definitions and three structures. A fresh import of `SeaTranslations.Result` repeated all 178 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
8ff5cc73c8b852b2ada21702ab1bf71b57e57f1dcae163b4b0eeb2d53030e31f  SHA256SUMS
5cba6637e03d809c78a9d215c7b57077019822bac622ad50a9eac710441ef3eb  verify.py
1d7f8ff3e13c93aadff17068daf802bafc3867feaf5395c6cede8aaee8277d12  parent objects.tsv
6822e93724eb49b10bb88cc92bd1888e393a0779ff412144234407317c4a60d2  objects.tsv
17b2049aa4fc16692cbe7da7cb3a003d7af242c31b88f0deaa8b83ad551d6ef3  Audit.lean
e743d894726cc55134a89c71df74d5642ab1af3617b171e2543aff269934dea3  Audit.log
```
