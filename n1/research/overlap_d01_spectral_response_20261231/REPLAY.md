# Checking the positive height measure

[Entry](SeaFilter/Result.lean) · [Verifier](verify.py) · [Local source digests](SHA256SUMS) · [Parent package](../overlap_d01_sea_translations_20261231/REPLAY.md)

The direct input is the [prescribed-neighbour theorem](../overlap_d01_sea_translations_20261231/README.md) at `d3c36df180fbebfeabc5b6450fe333937fe8ff8a`. Parent verifiers and their source locks are pinned recursively.

## Independent replay

From the repository root, use Python 3.9 or newer and the Lean 4.19.0 environment specified by the [native manifest](../mass_gap_formal_20261227/lake-manifest.json). Start with the source and declaration audit. The next command rebuilds the project closure with CPU only in a new directory. The last command illustrates reading that completed build and running a new joint import.

```sh
p=n1/research/overlap_d01_spectral_response_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/height-law-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/height-law-build" --out "$PWD/height-law-import"
```

The default library lookup checks the package revisions. A separately provisioned installation may pass `--lean` and one `--library` per library root. The caller then supplies the correct dependency versions. The verifier rejects a project namespace in the library path.

## Reuse a completed parent build

If you already have an intact 374-module build from the parent verifier, use it read-only. For example, given the parent build directory `symmetry-build` in the working directory, the following command compiles the 35 new modules and imports their entry. Supply the same Lean environment on both runs.

```sh
p=n1/research/overlap_d01_spectral_response_20261231
parent="$PWD/symmetry-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/height-law-only"
```

The parent receipt is the one produced by your own trusted run. The verifier checks the upstream source bytes against the repository, their hashes and the object and report hashes before starting a new module. A recorded import of `height-law-only` needs the same `--cache` and `--receipt`. You can also give several caches with disjoint namespaces and the joint parent receipt.

## Recorded run

The run used Linux CPU and Lean 4.19.0, commit `6caaee842e94`. The 35 local modules were compiled in dependency order with `lean -j1 --trust=0 -o SeaFilter/NAME.olean SeaFilter/NAME.lean`. A build key covers each source and the hashes of the directly imported local objects in order. Each key was checked again for the final import. Upstream objects came from the eleven previously verified build roots. They were reused after checking the exact sources, objects and axiom reports against the parent receipt.

In the command below `work` is the local module build directory, `p` the package directory, `up` the array of eleven cache roots for sea rows, rotations, geometry, widths, height spectators, partial observation, open transports, coordinate budgets, endpoint tests, adjacent responses and lattice symmetries, in that order, and `libs` the provisioned library roots. The receipt comes from the last of those builds. The output directory is new. The recorded joint import is in `audit01`.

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
| Prescribed neighbours | 44 | 178 |
| Positive height law and compressed records | 35 | 192 |
| Complete project closure | 409 | 2175 |

The 192 locally queried names are 153 theorems and 39 definitions. A fresh import of `SeaFilter.Result` repeated all 192 queries. Their sorted reports agree with the individual compiler reports and use only standard axioms. This is an incremental verification with joint import. The complete source-build command above is provided for independent replication.

The source verifier rejected drift, an omitted query, a duplicate query, an unresolved import, an unreachable module, an added axiom and a placeholder proof in isolated copies. The report checker rejected a missing declaration, a nonstandard axiom and an unrelated diagnostic.

Recorded SHA-256 values follow. Build outputs can vary across environments.

```text
c92539b0b448e710fd0e084b54e264899979d1e20f4f66fdebff50bf46df416d  SHA256SUMS
f1e857d083e8f24a3d5763468bcc1a030b44a6a457ccf3d3e7261b598dff7341  verify.py
6822e93724eb49b10bb88cc92bd1888e393a0779ff412144234407317c4a60d2  parent objects.tsv
55650279a7f100869bb0e6fb48e3c928688c0be4e383dc2a8cf440d0e55ca8c3  objects.tsv
6699a0eff67d781b42347a17a0cf0b2bb621299be6f2eb796db065bc80a58bbd  Audit.lean
9e8a12a0239c48fff96419f1425c3e350dd0083597e0b9956dd22af5f316c09a  Audit.log
```
