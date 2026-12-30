# Checking both sector tests

## Reproduction

Use a checkout with both pinned commits, Git, Python 3.11 or
later and Lean 4.19.0, commit `6caaee842e94`. Build the locked
Lake dependencies in `../mass_gap_formal_20261227` including
`Mathlib.olean`. The Mathlib revision is
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
From the directory of this note run

```sh
python3 -I -B -W error check_wick.py
python3 -I -B -W error check_reflection.py
python3 -I -B -W error running/check_limits.py
python3 -I -B -W error verify.py --sources-only
out=$(mktemp -d)/build
python3 -I -B -W error -u verify.py --jobs 2 --out "$out"
python3 -I -B -W error audit_build.py "$out"
python3 -I -B -W error negative.py "$out"
```

The default run rebuilds all project objects, which takes
hours. `--got-objects PATH` reuses just the 2,107 historical
objects. `--input-objects PATH` reuses all 2,333 inputs, which
can be prepared with `--build-inputs-only --out PATH`.
The builder records reuse in `reused.txt`, compares the
corresponding sources exactly and replays the kernel check in
all three cases. To repeat only the kernel step on a completed
run use `--replay-only PATH`.

## What these checks cover

* [check_wick.py](check_wick.py) tests the covariance signs
  and sums three colours explicitly by rational Pfaffian
  recursion. [check_reflection.py](check_reflection.py)
  tests the sixteen-position geometry at six separations,
  including all displaced terms, their phases and the
  reflected order. These finite examples complement the
  limiting argument in Lean. [check_limits.py](running/check_limits.py)
  checks the adjoint, the normalization and the polarization
  convention of the six-field test independently.
* [inputs.py](inputs.py) uses Git objects from
  [the historical proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
  and [the lattice graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_dag_20261229/README.md)
  with the other sources at that revision listed in
  [inputs.tsv](inputs.tsv). The project graph has to be
  closed, acyclic and reachable. The aggregate input digest is
  `adfe4461b3bee7161bb1fe9692347d9a0e6b61572f0c1beb300eb698d44a5aff`.
* [verify.py](verify.py) compiles in an isolated output tree
  with restricted Lean paths. Each local file uses
  `-j1 --trust=0 -DwarningAsError=true`. It queries
  `#print axioms` for every named local definition, structure,
  abbreviation and theorem both separately and through
  [the joint module](running/Result.lean). It rebuilds the historical
  statement modules in isolation and compares the objects.
* The kernel driver is generated from the pinned
  [Replay.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/Replay.lean).
  It checks origins and declaration kinds, both wrapper types
  and each argument and conclusion of `grid_cumulant` and
  `SectorRunning.both`. It
  replays the dependency closure of all local roots and
  `GoT.gapOfTheory` in an empty kernel, comparing the accepted
  declarations to their inputs. Native reduction hooks and
  axioms beyond the standard three are disallowed.
* [audit_build.py](audit_build.py) checks a retained output
  independently of the builder. It recounts the files, imports,
  roots and both sets of reports, and checks the replay log.
  [negative.py](negative.py) makes one change at a time in
  a temporary copy and requires the audit to fail. A check of
  a log alone cannot validate proofs. Use the kernel replay.

The [optional positive-mass test](running/positive.md) uses
another PR as well and has its own instructions. It is outside
the 97 local modules.

## Author's checks on 30 December 2026 UTC

The time-axis tests checked 576 ordered pairs of fermion
letters, 81 assignments for the fourth moment and 54 for the
six second moments. They gave `748/81 3 3 0 0 1/243 3` and
connected value `2/9`. The reflection tests checked 42 first
and 42 doubled words, up to sixteen fermion letters. At
$R=32$ the largest second-moment bound for the deviation
from the limiting constant was about $3.42\cdot10^{-9}$.
The free two-point checks verified six adjoints and 22,464
matrix entries at 624 nonzero integral displacements. All 288
polarizations at time gaps one and two agree. These are
free-field checks at the specified points.

The joint graph contains 2,430 modules and 4,283 project
imports. The 97 local modules have 450 named roots, including
248 theorems, 162 definitions, 21 structures and 19
abbreviations. Among the individual axiom reports, 411 name
`propext`, `Classical.choice` and `Quot.sound`, 20 name
`propext` alone and 19 report no axioms.

The author's run used `--input-objects` with 2,333 prior
objects and `--jobs 2`. All 97 local modules were built in this
run. The replay included 10,374 modules with external imports
and accepted 74,366 constants. It checked both
`GoT.gapOfTheory` and `SectorRunning.verified` together
with the local roots. The independent count agrees and all
23 corruptions were rejected.

| Artifact | SHA-256 |
|---|---|
| Manifest | `1f34dc273bba4fc40f1c75c959095df3ff894ccd9dcf2f959dcb589aea65b9bf` |
| Driver | `415e66883f8231915cb31ddf7f30b09dab20e57fb5bcfa60d6a54210de0be182` |
| Root roster | `c19f847d380a873e6ab8d7a9f2d7248e8e68b387d92fb8038f7f1bbc286ca37c` |
| Reports | `124475ea23767a45648d33db3f60657cc3e832b6e829adcd6c431100ca944a69` |
