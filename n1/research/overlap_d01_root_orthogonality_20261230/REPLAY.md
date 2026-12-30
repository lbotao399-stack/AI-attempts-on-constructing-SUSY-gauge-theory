# Replay of the root rotation and color decomposition

The entry is [SeaRoots.Application](SeaRoots/Application.lean). The [local source lock](SHA256SUMS) covers the 26 Lean files. [verify.py](verify.py) pins the [parent verifier](../overlap_d01_projected_sea_rows_20261230/verify.py) and [parent sources](../overlap_d01_projected_sea_rows_20261230/SHA256SUMS), which in turn pin the 61 native inputs and the shared helper. Between source base `2f9547d99cefc3987e5c5a3b0fc4e190f476425c` and integration base `a0e7d4833fa8806219d09eae3ab9492e969c96dc`, the 91 imported sources, parent driver, two parent lock files, [Paths](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) and [Source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) agree.

## Running the checks

Use Python 3.9 or later at the repository root. The first command checks source locks, imports, closure and query coverage. The second compiles the complete project source closure in a new output directory. The third reuses that build and runs a fresh joint import.

```sh
p=n1/research/overlap_d01_root_orthogonality_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/roots-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/roots-build" --out "$PWD/roots-audit"
```

Use the provisioned Lean 4.19.0 project and Mathlib versions in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json). The default library lookup checks the installed commits through the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can use `--lean` and repeated `--library` paths as in the [parent replay](../overlap_d01_projected_sea_rows_20261230/REPLAY.md). In that mode the caller verifies the external library versions.

For a separate parent cache, use `--recorded` on the local build with `--cache` pointing to the parent build and `--receipt` pointing to its previously verified `objects.tsv`. This compares upstream sources, objects, logs and query counts against the provided receipt. The two directories must not shadow each other's packages. The local build contains `SeaRoots/*.lean`, their objects and a log named after each module's basename in the build root. A recorded audit relies on the provenance of the retained outputs. Use `--build` for a fresh reconstruction.

## Recorded run

A Linux CPU worker compiled all 26 new modules under Lean 4.19.0 (commit `6caaee842e94`), `-j1 --trust=0`. The build reused the parent objects after checking the upstream receipt. An independent process then imported the complete entry and queried every explicit local declaration again. No new diagnostic or nonstandard axiom was accepted. The inherited `abel_nf` suggestion in `XuGap.ActualU2GWAlgebra` is handled by the parent report rule.

| Disjoint source set | Modules | Axiom queries |
| --- | ---: | ---: |
| Original native dependencies | 61 | 530 |
| Positive-sea two-row estimates | 30 | 216 |
| New root rotation and path results | 26 | 127 |

The 127 names consist of 100 theorems, 23 definitions, two abbreviations, one inductive type and one structure. The final import repeats those names. In isolated copies the verifier rejected source drift, missing and duplicate queries, a missing import, an unreachable module, an added axiom and a proof placeholder. The report checker rejected a missing report, an unexpected axiom and an extraneous warning.

SHA-256 values below identify the recorded run. Object and report hashes can depend on the build environment.

```text
0ef18968fb172fe172d041c709f823a9a9c9c2ce450ad998b4220cece288ed12  SHA256SUMS
2c5f0c911fc69cb5fe0cf4968e76eba7b8ab2fbbd479cda8eb46be142796fbb9  verify.py
05f3dba8861d5dff6aae73fe8244054caaba2756c6eb71a481b05ca33f580700  parent objects.tsv
eca83437747c09962a246ca92affd74652846d1306ee4369c8c21bc0f4be866d  objects.tsv
4d9fb4f90a9303f0be8d468fa322555bb43d12b6392c1723f1b19b678380c019  Audit.lean
9f1faf56086952da26f587c5d946d2bafcd70f828c0f9c243deaf14adc948217  Audit.log
```
