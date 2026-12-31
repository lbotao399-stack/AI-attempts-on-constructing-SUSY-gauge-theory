# Verification of centered congruence

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaSquare/Result.lean) · [Parent audit](../overlap_d01_ordered_roster_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaRoster.Result` | 792 | 3670 |
| New `SeaSquare` proofs | 29 | 118 |
| Total | 821 | 3788 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_centered_congruence_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/centered-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/centered-build" --out "$PWD/centered-import"
```

A previously verified monolithic parent build can instead supply the 792 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/ordered-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/centered-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 29 new sources with `lean -j1 --trust=0 -o SeaSquare/NAME.olean SeaSquare/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 792 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the twenty-one disjoint source and object roots of the parent audit, through the ordered-roster proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 90 theorems and 28 definitions were queried again after importing `SeaSquare.Result`. The 118 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, disconnected the contraction proof from the entry, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Exact arithmetic](centered.py) ran on Linux CPU with `python3 -I -B -W error centered.py`. It tested the radial algebra at four heights and the charge congruence in sixteen height and mass combinations. The bordered Pfaffian calculations used the unscaled branch numerator on each row and restored the squared scales for all pairs. Of 432 cases, 145 were nonzero, including 13 nonzero values at zero mass. In 15 negative controls the incorrect use of the full complement on both ends changed the answer. A separate rational parametrization checked 16042 angular increments and high-slot bounds. These examples test the finite algebra.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
b62a37654ff6bf24480d0a7794e03f595b30a4a914d6ce910a952960072fce7e  SHA256SUMS
de900c5dff73b5136e42195e83310a675ca835400c6ad45f971d5c7b24708647  verify.py
4325dc523b69daef320fa252c294957ba9ef91e439f733288b7cdac997856658  parent/objects.tsv
ef781daedee42b37eed0935b1985430fb8c6bffedf829bb080793be5a853fc7d  audit01/objects.tsv
5f9ce2754236a6e6be083bc0d3569723c685678f1c8096bb0b9cb24e2359680c  audit01/Audit.lean
5c3c8556175d2a7659daac80f2fc55d6aca6c0890c861fe5d4446af93c780a22  audit01/Audit.log
0c5d4b31f33b0ec93f43faf9338c85516be1c2f6d4ab7085446737790e92b591  centered.py
```
