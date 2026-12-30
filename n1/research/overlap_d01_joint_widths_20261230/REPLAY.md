# Replay of joint widths and Borel rows

The [entry](SeaWidths/Application.lean) imports the complete local development. The [source lock](SHA256SUMS) covers 21 Lean files. [verify.py](verify.py) pins the [geometry package](../overlap_d01_measured_path_geometry_20261230/verify.py) and its [source lock](../overlap_d01_measured_path_geometry_20261230/SHA256SUMS). The parent checks recursively cover the root rotations, sea rows and their original inputs. All 157 checked upstream paths agree between the source base `0592fd543e3046637c38069e0917481e4c576747` and the integration base `063273b18dcfe0150ea015b9bb54e8a221c1763a`.

## Running the checks

Use Python 3.9 or later at the repository root. The first command checks source locks, imports, closure and query coverage. The second compiles the complete project source closure in a new output directory. The third reuses that build and runs a fresh joint import.

```sh
p=n1/research/overlap_d01_joint_widths_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/widths-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/widths-build" --out "$PWD/widths-audit"
```

Use the provisioned Lean 4.19.0 project and Mathlib versions in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json). The default library lookup checks the installed commits through the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can use `--lean` and repeated `--library` paths as in the [parent replay](../overlap_d01_measured_path_geometry_20261230/REPLAY.md). In that mode the caller verifies the external library versions.

For retained objects, use `--recorded` on the local build. Supply each upstream build directory with a separate `--cache` and give the verified parent `objects.tsv` with `--receipt` when using caches. Each project module must resolve in exactly one tree. Local reports may use the module basename in the build root. The verifier checks all upstream source, object and report hashes against the supplied receipt. A recorded audit relies on the provenance of those objects. Use `--build` to regenerate them from source.

## Recorded run

A Linux CPU worker compiled all 21 new modules under Lean 4.19.0 (commit `6caaee842e94`), `-j1 --trust=0`. The build reused the parent objects after checking the upstream receipt. The final passing per-module invocations took a total of 212.48 seconds at a peak of 2,585,920 KiB RSS. An independent process then imported the complete entry and queried every explicit local declaration again in 129.09 seconds at a peak of 2,541,560 KiB RSS. No new diagnostic or nonstandard axiom was accepted. The inherited `abel_nf` suggestion in `XuGap.ActualU2GWAlgebra` is handled by the parent report rule.

| Disjoint source set | Modules | Axiom queries |
| --- | ---: | ---: |
| Original native dependencies | 61 | 530 |
| Positive-sea two-row estimates | 30 | 216 |
| Root rotation and path results | 26 | 127 |
| Measured path estimates | 28 | 147 |
| New joint widths and Borel rows | 21 | 90 |

The 90 names consist of 78 theorems, 10 definitions and two structures. The final import repeats those names. In isolated copies the verifier rejected source drift, missing and duplicate queries, a missing import, an unreachable module, an added axiom and a proof placeholder. The report checker rejected a missing report, an unexpected axiom and an extraneous warning.

SHA-256 values below identify the recorded run. Object and report hashes can depend on the build environment.

```text
466fd460d4cccd2f717d19487ef5f9b9ee8dae2b1b41389a07df4223e401f98c  SHA256SUMS
f1a75df9b0ed80a43089d843189fa4810924bd70e4035b4658645a15861d2165  verify.py
34040f8c4480744d49105c59230a5b4f8334d462c3e3f91038045146e7272f75  parent objects.tsv
7def138828033ac203e6c320c42b22b780e30604d199d9d66e8e794c19759367  objects.tsv
48793b45e1d5dfb277bd464254eba712f928ee28b9fda0df4c8f446c1a3776e2  Audit.lean
a45a958126fadf044be4add563ed5f016d699ff4c2a2c0bf910a3a5f4337b1db  Audit.log
```
