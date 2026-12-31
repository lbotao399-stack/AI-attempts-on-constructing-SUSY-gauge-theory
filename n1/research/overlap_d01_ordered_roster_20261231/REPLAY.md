# Verification of ordered spectral insertions

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaRoster/Result.lean) · [Parent audit](../overlap_d01_four_measurements_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaFour.Result` | 736 | 3444 |
| New `SeaRoster` proofs | 56 | 226 |
| Total | 792 | 3670 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_ordered_roster_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/ordered-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/ordered-build" --out "$PWD/ordered-import"
```

A previously verified monolithic parent build can instead supply the 736 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/quartets-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/ordered-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 56 new sources with `lean -j1 --trust=0 -o SeaRoster/NAME.olean SeaRoster/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 736 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the twenty disjoint source and object roots of the parent audit, through the four-slot proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 149 theorems, 73 definitions, two abbreviations and two structures were queried again after importing `SeaRoster.Result`. The 226 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected the thin-column argument from the entry, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Exact arithmetic](profiles.py) ran on Linux CPU with `python3 -I -B -W error profiles.py`. In 252 rational bordered Pfaffian evaluations, 157 values were nonzero, including 19 nonzero evaluations at zero mass. The independent matching count checked 5461 ordered binary label profiles and 28 thresholds. Four overfilled-quartet controls give vanishing complete words despite an unbounded individual matching as the mass tends to zero. These are finite arithmetic tests.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
9ad99b937fa500202bb6e9fa984d5f0edb3cede1f35675f2d0defad4c93faf42  SHA256SUMS
1aff228c710cb7e6598c5906b28aece52706240f385afef30143010248ab309a  verify.py
f430704ad04dbfc123d534031bdbaee269a7cf94b4e61a1a278ca65d64effc56  parent/objects.tsv
4325dc523b69daef320fa252c294957ba9ef91e439f733288b7cdac997856658  audit01/objects.tsv
b71fc051f8d3c0668172241a005044d0327ded8e9af2d028342690a7a59cba25  audit01/Audit.lean
08aefebcadb64df3f567b70a8570b4c5cc9ef141fe6a82456bc770f8e4afa539  audit01/Audit.log
75b19a1168a81a52f4a749fdf7f8bd2267e5c41944b8ad83952e275079d945aa  profiles.py
```
