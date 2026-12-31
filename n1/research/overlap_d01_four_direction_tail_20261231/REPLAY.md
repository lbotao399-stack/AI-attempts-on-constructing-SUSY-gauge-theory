# Verification of the four-direction estimate

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaTrim/Result.lean) · [Parent audit](../overlap_d01_centered_congruence_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaSquare.Result` | 821 | 3788 |
| New `SeaTrim` proofs | 26 | 107 |
| Total | 847 | 3895 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_four_direction_tail_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/four-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/four-build" --out "$PWD/four-import"
```

A previously verified monolithic parent build can instead supply the 821 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/parent-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/four-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 26 new sources with `lean -j1 --trust=0 -o SeaTrim/NAME.olean SeaTrim/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 821 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the twenty-two disjoint source and object roots of the parent audit, through the centered congruence. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 81 theorems and 26 other declarations were queried again after importing `SeaTrim.Result`. The 107 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected the parameter estimates from the entry, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Rational tests](tail.py) ran with `python3 -I -B -W error tail.py` on Linux CPU. The independent variable scales four or five coordinates before the fixed branch map. The test uses three charge quartets and the unscaled branch numerator. These fixed block factors preserve the bound on polynomial degree. At seven consecutive integer arguments, exact elimination evaluated 1008 bordered Pfaffians for 144 configurations of the test. All 144 readings at the natural scale were nonzero. The fourth difference was nonzero for 64 of the rank-four tests, including 18 at zero mass. The fifth difference vanished for every four-direction test and failed to vanish for 51 of the five-direction controls. Another 1280 exact budgets checked both radius branches and the exception cost. The final 87 scalar examples show how an event with probability going to zero can still cost order one in energy. The tests do not estimate the physical law.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
2d36a515de0fb3b3caa6c5558acdb0e50ec650ad18040334087cc1041bdfe6fe  SHA256SUMS
6f1241c491078c815b996b45a6e087380fd34332b3aa2228e891d19b22c5ca47  verify.py
ef781daedee42b37eed0935b1985430fb8c6bffedf829bb080793be5a853fc7d  parent/objects.tsv
708b996fd6502d66d09d5d748fcc9021ad2c805d2c0c6d65e20223cc69d1e335  audit01/objects.tsv
df10cf76310f444b45866ee87cbf72c19c9d1fe66a4a090d2ee04d2f2030874f  audit01/Audit.lean
b741ab489252e53fd5c4be97428ddc21b59882fd9d91fda0cf315ef2adc8e09d  audit01/Audit.log
41a2bb017bae9de4a8045e5d7efbf7c71483c3fa93980cdaf25b1ee39ae54747  tail.py
```
