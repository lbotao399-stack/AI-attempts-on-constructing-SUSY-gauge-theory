# Replay of complex height tests

The [entry](SeaSpectator/Result.lean) imports the complete local development. The [source lock](SHA256SUMS) covers 20 Lean files. [verify.py](verify.py) pins the [joint widths package](../overlap_d01_joint_widths_20261230/verify.py) and its [source lock](../overlap_d01_joint_widths_20261230/SHA256SUMS). The parent checks recursively cover path geometry, root rotations, sea rows and their original inputs. All 180 checked upstream paths agree between the source base `77716e5691abaab7f3819a5102a703f2797b8aa9` and the integration base `a5be76564d7d208788adb009d29442c76077a631`.

## Running the checks

Use Python 3.9 or later at the repository root. The first command checks source locks, imports, closure and query coverage. The second compiles the complete project source closure in a new output directory. The third reuses that build and runs a fresh joint import.

```sh
p=n1/research/overlap_d01_height_spectators_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/spectator-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/spectator-build" --out "$PWD/spectator-audit"
```

Use the provisioned Lean 4.19.0 project and Mathlib versions in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json). The default library lookup checks the installed commits through the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can use `--lean` and repeated `--library` paths as in the [parent replay](../overlap_d01_joint_widths_20261230/REPLAY.md). In that mode the caller verifies the external library versions.

For retained objects, use `--recorded` on the local build. Supply each upstream build directory with a separate `--cache` and give the verified parent `objects.tsv` with `--receipt` when using caches. Each project module must resolve in exactly one tree. Local reports may use the module basename in the build root. The verifier checks all upstream source, object and report hashes against the supplied receipt. A recorded audit relies on the provenance of those objects. Use `--build` to regenerate them from source.

## Recorded run

A Linux CPU worker compiled all 20 new modules under Lean 4.19.0 (commit `6caaee842e94`), `-j1 --trust=0`. The build reused the parent objects after checking the upstream receipt. The final passing per-module invocations took a total of 199.26 seconds at a peak of 2,595,420 KiB RSS. An independent process then imported the complete entry and queried every explicit local declaration again in 115.48 seconds at a peak of 2,544,724 KiB RSS. No new diagnostic or nonstandard axiom was accepted. The inherited `abel_nf` suggestion in `XuGap.ActualU2GWAlgebra` is handled by the parent report rule.

| Disjoint source set | Modules | Axiom queries |
| --- | ---: | ---: |
| Original native dependencies | 61 | 530 |
| Positive-sea two-row estimates | 30 | 216 |
| Root rotation and path results | 26 | 127 |
| Measured path estimates | 28 | 147 |
| Joint widths and Borel rows | 21 | 90 |
| New complex height tests | 20 | 97 |

The 97 names consist of 73 theorems, 23 definitions and one abbreviation. The final import repeats those names. Its 97 reports agree with the module reports after sorting. For each new module the recorded build key was also checked against the source digest and the digests of the directly imported local objects, in import order. In isolated copies the verifier rejected source drift, missing and duplicate queries, a missing import, an unreachable module, an added axiom and a proof placeholder. The report checker rejected a missing report, an unexpected axiom and an extraneous warning.

SHA-256 values below identify the recorded run. Object and report hashes can depend on the build environment.

```text
54dc86834520db1e5f91c85dffa3a7d092c402add5f24044af0d5305b594b913  SHA256SUMS
f70b07b734697085bb42a1ca6a7b074963f1afa8825aa594a38ca3a65b7b2f3c  verify.py
7def138828033ac203e6c320c42b22b780e30604d199d9d66e8e794c19759367  parent objects.tsv
217687754285a574345f3783d943573899d68a59fda3368eaa0bc14c0c858b8c  objects.tsv
0a235577172a9660d66f6c1641a8f931d9b11c5939db8f3a5c3c3753538dd58d  Audit.lean
3cfc6d26bf655f0db452da718c2d248e8d7aaa17ec2eb409a52e6054aeaa3efb  Audit.log
```
