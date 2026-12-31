# Verification of the measured paths and the restored contact

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaMeasured/Result.lean) · [Parent audit](../overlap_d01_retained_pairs_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaChiral.Result` | 636 | 3096 |
| New `SeaMeasured` proofs | 49 | 137 |
| Total | 685 | 3233 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_measured_energy_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/measured-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/measured-build" --out "$PWD/measured-import"
```

A previously verified monolithic parent build can instead supply the 636 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/retained-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/measured-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 49 new sources with `lean -j1 --trust=0 -o SeaMeasured/NAME.olean SeaMeasured/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 636 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the eighteen disjoint source and object roots of the parent audit, through the retained-pair proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 98 theorems, 34 definitions and five structures were queried again after importing `SeaMeasured.Result`. The 137 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected the torus branch from the entry, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Exact arithmetic](readings.py) ran on Linux CPU with `python3 -I -B -W error readings.py`. There were 187 periodic interval tests, 168 signed path sums and 864 scans on positive finite spectra with and without kernel lines. The tests verified the contact budget and its exact integrated divisor cost. In 12 scans the sum of per-height maxima strictly exceeded the maximum after summation. In 158 signed sums a draw-dependent alignment before cancellation violated the fixed-coefficient bound. These are finite algebra controls on synthetic arrays.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
f45ca222cb06de0dc90e7aae9c969372e0b3adac26fb789c726f533ba585afe5  SHA256SUMS
30cb623774098cc0ac74410294393e57f0f56f406d9a0987b816e3cb3ab63dbd  verify.py
d0885ac9587a816fd85b87d38a0da52b24d5cc668cc23fee36a6dd93d6aa8dd7  parent/objects.tsv
f89e801bdbcafbc4c7289c09b08b061ae6f10a1436235a578ddd412c10d57374  audit01/objects.tsv
c8ea28355f6ae62f3e14c1594f7259e3d359f862011f29d040361bc4cfa7122b  audit01/Audit.lean
d2e38cbaa43f63cba02d81ee35288d7221dd76d6f4b6bf515ecab07204cc918f  audit01/Audit.log
0bfa5a23f91b600acf7e2c904775f3c3684b8c5c208c62df68b381484100275e  readings.py
```
