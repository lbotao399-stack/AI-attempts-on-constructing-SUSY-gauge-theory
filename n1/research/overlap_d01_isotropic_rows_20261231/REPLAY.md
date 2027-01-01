# Verification of isotropy and field-dependent selection

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaIsotropy/Result.lean) · [Parent audit](../overlap_d01_all_record_pairs_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaLocal.Result` | 559 | 2877 |
| New `SeaIsotropy` proofs | 36 | 109 |
| Total | 595 | 2986 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_isotropic_rows_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/selection-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/selection-build" --out "$PWD/selection-import"
```

A previously verified monolithic parent build can instead supply the 559 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/record-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/selection-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 36 new sources with `lean -j1 --trust=0 -o SeaIsotropy/NAME.olean SeaIsotropy/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 559 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the sixteen disjoint source and object roots of the parent audit, through the full-record proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 88 theorems, 20 definitions and one structure were queried again after importing `SeaIsotropy.Result`. The 109 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected a module, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

The finite examples were checked on Linux CPU with `python3 -I -B -W error selections.py`. The 81 ensembles, 486 exact quartet evaluations and 5,400 chord cases passed. Removing the cross term produced the expected failures on 182 cases. The general example in [SELECTION.md](SELECTION.md) is an analytic argument.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
a0e57070ffecbaae415da45058d1607209b541beb311355758f5f443da5ebd85  SHA256SUMS
f4db2a42b61188c8b110354c8ef495e69d18cb907bc24cd7c2a1ee70c9ee9e0b  verify.py
0313041e65a0606d5bc616dc27014ec48b730074b59cb60c0c6d10a9bb99885e  parent/objects.tsv
4ff955bc7d638114333b5007a664fda253f3c1631c37caa7bd32de014d71d4d8  audit01/objects.tsv
0683cbe5560b32f6f1dc80e3dccd2372052f79a78f30bda63534e97f8c5bea76  audit01/Audit.lean
e88984f5a78eb33c47984ff51495bb9fd7e9bb6b70dbabc64fcd8b02821bdd61  audit01/Audit.log
86b9645f0a9dd3bedd6d76a36eba9bacbf8b2c654f6ab11f4803e97db074557c  selections.py
910a922d4dd821afe92910d06e2f6c10f0fdae076b9a652165f895f0d5936b05  parent/examples.py
```
