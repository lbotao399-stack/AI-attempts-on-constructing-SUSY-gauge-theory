# Replay of the positive-sea row estimates

The entry is [SeaRows.Window](SeaRows/Window.lean). The [input table](inputs.json) gives repository paths and hashes for all imported project sources outside this directory. [SHA256SUMS](SHA256SUMS) covers every new Lean file. The input table, audit helper and package lock are pinned by the two drivers. The original input base was `8e76a09aafa779c5f47828d5d1c6a19b46b5b558`. All 61 Lean inputs, the helper, the package lock and the two physical references `source.md` and `sharp.md` are unchanged at integration base `fc1e8987fc5b7e8274b9b7cc3e04e91f786e0233`.

## Reproduction

Use Python 3.9 or later from the repository root. The first command checks source hashes, the import closure and name coverage without invoking Lean. The second needs a new output directory and a provisioned Lean 4.19.0 and Mathlib environment.

```sh
p=n1/research/overlap_d01_projected_sea_rows_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/sea-build"
```

By default the [shared helper](../mass_gap_h1_native_point_transfer_20261228/verify.py) checks the installed package commits in [the base project](../mass_gap_formal_20261227/lake-manifest.json) and obtains dependency directories through Lake. With a separately provisioned tree, give `--lean` the path of the Lean executable and repeat `--library` for Mathlib and each of its dependencies. In this mode the caller must verify those external versions. The driver excludes external directories containing `XuGap` or `SeaRows` objects. It builds the project modules in dependency order with `-j1 --trust=0`, checks the axiom output, writes `objects.tsv` and runs a separate import with the full local query list.

To reuse the build for another import, supply the same library options if applicable.

```sh
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/sea-build" --out "$PWD/sea-audit"
```

This mode requires matching source bytes, existing objects and matching reports. It records the hashes of the supplied objects and uses them for a fresh import. To verify the construction of the objects from source use `--build`.

## Recorded run

Linux CPU, Lean 4.19.0 (`6caaee842e94`), one thread, `--trust=0`, separately provisioned libraries. The 61 inherited modules gave 530 queries. We reused 46 objects from the earlier native transfer verification and compiled the other 15 native modules. We compiled all 30 new modules with 174 theorems, 36 definitions and six abbreviations. The final import checked all 216 local names again. The counts in the table are disjoint.

| Set | Modules | Queries |
| --- | ---: | ---: |
| Upstream project closure | 61 | 530 |
| Local sources | 30 | 216 |

The reports allowed only `propext`, `Classical.choice` and `Quot.sound`. One inherited file, `XuGap.ActualU2GWAlgebra`, has the recognized `abel_nf` tactic suggestion. No other extraneous diagnostic was accepted. Isolated negative tests rejected changes to source bytes and the input lock, a skipped query, an unresolved import, an unreachable source, an inserted axiom and four malformed or unapproved reports.

Recorded SHA-256 values identify this run. Build paths, object serialization and ordering can affect hashes in other environments. Compare the source bytes, declarations and axiom sets independently.

```text
4a8be45a78b3d197fff4c04efdd6f4547bc399f456e88bbdccd4364dad2eff1c  SHA256SUMS
ccb1d3e376a75ac26fac2096b67f39bc05e0c325e8af030b7e277ec115429f49  inputs.json
284bb7cf3124c99df8f8e83de53684333d475d597864316007a5deaeca1da6dd  verify.py
8f306ff92bd19903ce0b186ecf22a70ea678e2a28a074f01049a5267ddb9c3ac  Audit.lean
bbc0935a98e367c6a1aa94aec1f30c89525c93ba0c8f07e35c2ba10a7484c01b  Audit.log
05f3dba8861d5dff6aae73fe8244054caaba2756c6eb71a481b05ca33f580700  objects.tsv
```
