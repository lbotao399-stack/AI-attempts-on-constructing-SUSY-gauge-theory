# Inverse-height proof verification

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaMoment/Result.lean) · [Parent audit](../overlap_d01_vacuum_comparison_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaRatio.Result` | 492 | 2601 |
| New `SeaMoment` proofs | 29 | 122 |
| Total | 521 | 2723 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_inverse_height_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/moment-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/moment-build" --out "$PWD/moment-import"
```

A previously verified monolithic parent build can instead supply the 492 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/comparison-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/moment-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 29 new sources with `lean -j1 --trust=0 -o SeaMoment/NAME.olean SeaMoment/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 492 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the thirteen disjoint prior roots of the parent audit, followed by the root containing the parent comparison modules. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 101 theorems and 21 definitions were queried again after importing `SeaMoment.Result`. The 122 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected a module, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
185e17e05de04f555fdf3590b5431312fbba274c4f625386971849677aa42247  SHA256SUMS
11a14a8923bebf01d4dfbf00e8b2fe17e14141f1fb8011b242e1cb1b5e16bfa7  verify.py
02db4ba41500553c0ca471c7325343954a660d76bf731b26c5e24a6f0a863d82  parent/objects.tsv
d0260d51b4783dba43d0699bb0f22049dd3df863563af3b1a51dcda28eb169bd  audit01/objects.tsv
0755b9cf055e6957576a5bc9d0ad6a6aedfd8610279b825131d6d901479eecb7  audit01/Audit.lean
4c9a856e91db3afbc8cd3a55ae67a117def1854ed1283812570697f9f938092e  audit01/Audit.log
```
