# Replay of the measured path estimate

The [entry](SeaGeometry/Measured.lean) imports the complete local development. The [source lock](SHA256SUMS) covers 28 Lean files. [verify.py](verify.py) pins the [root package](../overlap_d01_root_orthogonality_20261230/verify.py) and its [source lock](../overlap_d01_root_orthogonality_20261230/SHA256SUMS). The parent checks recursively cover the sea rows and their original inputs. All 126 checked upstream paths agree between the source base `c083e76aeff430751d15b321698d9344705f5f8a` and the integration base `09821f4c64d034af0dd6ca2d9fd92458e719d9f6`.

## Running the checks

Use Python 3.9 or later at the repository root. The first command checks source locks, imports, closure and query coverage. The second compiles the complete project source closure in a new output directory. The third reuses that build and runs a fresh joint import.

```sh
p=n1/research/overlap_d01_measured_path_geometry_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/geometry-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/geometry-build" --out "$PWD/geometry-audit"
```

Use the provisioned Lean 4.19.0 project and Mathlib versions in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json). The default library lookup checks the installed commits through the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can use `--lean` and repeated `--library` paths as in the [parent replay](../overlap_d01_root_orthogonality_20261230/REPLAY.md). In that mode the caller verifies the external library versions.

For retained objects, use `--recorded` on the local build. Supply each upstream build directory with a separate `--cache` and give the verified parent `objects.tsv` with `--receipt` when using caches. Each project module must resolve in exactly one tree. Local reports may use the module basename in the build root. The verifier checks all upstream source, object and report hashes against the supplied receipt. A recorded audit relies on the provenance of those objects. Use `--build` to regenerate them from source.

## Recorded run

A Linux CPU worker compiled all 28 new modules under Lean 4.19.0 (commit `6caaee842e94`), `-j1 --trust=0`. The build reused the parent objects after checking the upstream receipt. An independent process then imported the complete entry and queried every explicit local declaration again. No new diagnostic or nonstandard axiom was accepted. The inherited `abel_nf` suggestion in `XuGap.ActualU2GWAlgebra` is handled by the parent report rule.

| Disjoint source set | Modules | Axiom queries |
| --- | ---: | ---: |
| Original native dependencies | 61 | 530 |
| Positive-sea two-row estimates | 30 | 216 |
| Root rotation and path results | 26 | 127 |
| New measured path estimates | 28 | 147 |

The 147 names consist of 110 theorems, 31 definitions, five structures and one abbreviation. The final import repeats those names. In isolated copies the verifier rejected source drift, missing and duplicate queries, a missing import, an unreachable module, an added axiom and a proof placeholder. The report checker rejected a missing report, an unexpected axiom and an extraneous warning.

SHA-256 values below identify the recorded run. Object and report hashes can depend on the build environment.

```text
f857994beffc632380b9f81245d0089e0313925ae5cf6d1520ea8524dc7e4910  SHA256SUMS
73d3fdfa47a6fbf50c49a6dc46a021258fa42f43bbaf29c2d1c2b9a6478bd70f  verify.py
eca83437747c09962a246ca92affd74652846d1306ee4369c8c21bc0f4be866d  parent objects.tsv
34040f8c4480744d49105c59230a5b4f8334d462c3e3f91038045146e7272f75  objects.tsv
5374a5afaea23c7b4c3ed540d9f2db7db6347c55124222db3388152aed7f3a4a  Audit.lean
14891a46dd87384151346ab14e7dd9071b1c43fa896dab4c6bf7c34ce3976ebd  Audit.log
```
