# Full-record pair verification

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaLocal/Result.lean) · [Parent audit](../overlap_d01_inverse_height_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaMoment.Result` | 521 | 2723 |
| New `SeaLocal` proofs | 38 | 154 |
| Total | 559 | 2877 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_all_record_pairs_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/record-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/record-build" --out "$PWD/record-import"
```

A previously verified monolithic parent build can instead supply the 521 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/moment-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/record-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 38 new sources with `lean -j1 --trust=0 -o SeaLocal/NAME.olean SeaLocal/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 521 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the fourteen disjoint prior roots of the parent audit, followed by the root containing the inverse-height proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 125 theorems and 29 definitions were queried again after importing `SeaLocal.Result`. The 154 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected a module, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

The two [comparison examples](LIMITS.md) were checked on a Linux CPU with `python3 -I -B -W error examples.py`. All 60 parameter choices passed, with 1,440 exact four-dimensional matrix evaluations. These models test the stated algebraic consequences and do not simulate the interacting law.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
9ae5a0aaaac0879bc4cae06519a90060c5c79fbe6aa7bd8289a9d1b884619a78  SHA256SUMS
767581dc47ac34beb7d7a34a49a43b354a8a616e26588bc3a9de4a84eace5d6d  verify.py
d0260d51b4783dba43d0699bb0f22049dd3df863563af3b1a51dcda28eb169bd  parent/objects.tsv
0313041e65a0606d5bc616dc27014ec48b730074b59cb60c0c6d10a9bb99885e  audit01/objects.tsv
1a642f7cd41146016082171249232c0a740cee521d037157ca0dcd0b5eef88b3  audit01/Audit.lean
da2a84ec1fc07a1c9a73d566d10ef8434c1b148ee1ffb5c2ee3eeb0bc5f69053  audit01/Audit.log
910a922d4dd821afe92910d06e2f6c10f0fdae076b9a652165f895f0d5936b05  examples.py
```
