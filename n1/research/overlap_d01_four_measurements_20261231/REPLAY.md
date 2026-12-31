# Verification of four ordered slots

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaFour/Result.lean) · [Parent audit](../overlap_d01_measured_energy_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaMeasured.Result` | 685 | 3233 |
| New `SeaFour` proofs | 51 | 211 |
| Total | 736 | 3444 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_four_measurements_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/quartets-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/quartets-build" --out "$PWD/quartets-import"
```

A previously verified monolithic parent build can instead supply the 685 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/measured-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/quartets-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 51 new sources with `lean -j1 --trust=0 -o SeaFour/NAME.olean SeaFour/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 685 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the nineteen disjoint source and object roots of the parent audit, through the measured-row proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 153 theorems, 53 definitions, one abbreviation and four structures were queried again after importing `SeaFour.Result`. The 211 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected the rank-two mask test from the entry, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Exact arithmetic](quartets.py) ran on Linux CPU with `python3 -I -B -W error quartets.py`. All 160 four-row evaluations agreed with the complementary Pfaffian expansion. For each kernel dimension 0, 2 and 4 all eight samples gave nonzero endpoints. All samples at 6 and 8 gave zero. The script tested 432 combinations of multipliers and basis rows, and 2160 individually marked paths in 270 panels. In 269 panels the costs with fixed and changing divisors differed. The control spectra include a repeated interior quartet and the unit height. The models test finite algebra and sharp boundaries independently of the interacting-law estimates.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
59bb35b1f49acde17e2bb19d2579de46a90f8957725beccdbb4c4ecdc2a1d829  SHA256SUMS
abafeb01468400ba9614068ee742178c51b7db6ac0860b0c014fc065da01c9be  verify.py
d0885ac9587a816fd85b87d38a0da52b24d5cc668cc23fee36a6dd93d6aa8dd7  parent/objects.tsv
f430704ad04dbfc123d534031bdbaee269a7cf94b4e61a1a278ca65d64effc56  audit01/objects.tsv
d7bf108a7c4328b1bffb25c5e79db1c7b12dc7b42dcbac2e541445d4600bc951  audit01/Audit.lean
fab4ebb688bb670a1b19e84d06a4d1ffac889a09060f60da3a23c62982634973  audit01/Audit.log
5ec996d35b6e6bec97c2c44a14d29acc7d7466cb94f9a79c0e141e39ffd1bf7a  quartets.py
```
