# Verification of the retained pair and mass partitions

[Source lock](SHA256SUMS) · [Driver](verify.py) · [Full entry](SeaChiral/Result.lean) · [Parent audit](../overlap_d01_isotropic_rows_20261231/REPLAY.md)

The driver verifies the parent driver and its lock before resolving the complete project import graph. For the local package it checks exact source hashes, reachability, explicit declaration names and the one-to-one list of axiom queries. It rejects project modules that shadow the tracked sources in library roots. Counts exclude generated auxiliary declarations.

| Source set | Modules | Reports |
|---|---:|---:|
| Through `SeaIsotropy.Result` | 595 | 2986 |
| New `SeaChiral` proofs | 41 | 110 |
| Total | 636 | 3096 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_retained_pairs_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/retained-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/retained-build" --out "$PWD/retained-import"
```

A previously verified monolithic parent build can instead supply the 595 upstream modules. It is read-only. The driver checks every cached source against the repository and compares the complete parent receipt, including the object and axiom-report hashes, before importing the parent.

```sh
parent="$PWD/selection-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/retained-only"
```

## Recorded run

On Linux CPU, Lean 4.19.0 commit `6caaee842e94` compiled each of the 41 new sources with `lean -j1 --trust=0 -o SeaChiral/NAME.olean SeaChiral/NAME.lean`. Before the final audit the run checked a build key covering the local source and direct local import objects for each module. The 595 upstream modules were authenticated and reused. No rebuild of Mathlib or global kernel replay is claimed.

The final audit ran in a separate process. In the following command `work` holds the new sources, objects and individual logs. The array `up` contains the seventeen disjoint source and object roots of the parent audit, through the fixed-row isotropy proofs. The first root owns the complete extended `XuGap` namespace. The array `libs` contains the pinned library roots, `lean` is the compiler and `receipt` is the parent module receipt. The output directory must be new.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

All 86 theorems, 21 definitions and three structures were queried again after importing `SeaChiral.Result`. The 110 reports matched the individual ones after sorting. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Twelve isolated negative controls were rejected. They mutated a source, removed and duplicated queries, added an unknown import, substituted a second unresolved import for the low-window dependency, introduced a local axiom and a placeholder, supplied a missing report, a nonstandard dependency and an unexpected warning, and changed each of the two parent digests separately.

[Exact arithmetic](partitions.py) ran on Linux CPU with `python3 -I -B -W error partitions.py`. The 880 paths include repeated masses and heights, interior blocks, the endpoint at one and several kernel multiplicities. Several profiles have a non-monotone absolute response. The variation strictly exceeded the chord on 46 paths. Dropping the change of divisor failed on 95. Retaining only the change in the Pfaffian times the final spectral weight failed on 132. These are algebra tests. In particular the single unmatched kernel line tests the finite inequality beyond the physical charge assumption.

Recorded SHA-256 values follow. Object hashes are specific to the recorded build.

```text
684aab3586271584934941c6100916be4d263b2ccebec682a10391ce653b276f  SHA256SUMS
8bfe475e0cf98c0aec03b14989f87d85d9900bb090a9eee2c8e6559dc27e2c8e  verify.py
4ff955bc7d638114333b5007a664fda253f3c1631c37caa7bd32de014d71d4d8  parent/objects.tsv
d0885ac9587a816fd85b87d38a0da52b24d5cc668cc23fee36a6dd93d6aa8dd7  audit01/objects.tsv
4799271ec38f14b0968661951be6572ae9e58871020768529d66ea030a99aa7a  audit01/Audit.lean
d60c3983ff7efb0e776a2680f77f1539500c4cd723aee0f087cac6e6a10d30e0  audit01/Audit.log
c8313ed4803ca4693e8c68275b55723cc50b25881419a9313f18323a131b6f01  partitions.py
```
