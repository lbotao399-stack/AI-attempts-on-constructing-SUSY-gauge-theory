# Reproduce the vacuum comparison

## Requirements

Use the full Git history and a clean checkout with the Lake packages
built under [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/mass_gap_formal_20261227).
Commands below run from this directory. The Lean checks use Python's
standard library, Git, elan, Lean 4.19.0 (`6caaee842e94`) and the locked
libraries, including Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The two algebra controls also use NumPy and SciPy. The run here used
Python 3.12.14, NumPy 2.3.5 and SciPy 1.17.0.

[inputs.py](inputs.py) reads the 2,107 reachable sources of
[the historical GoT build](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
by Git object. The further 217 dependencies in [inputs.tsv](inputs.tsv)
come from [the input tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research), up to
[Energy.Family](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean).
The manifest includes the source digests, import graph, Git object
identities of upstream files and the local declaration queries.

## Run

A full rebuild uses a new directory. It can take hours.

```sh
python3 -I -B -W error verify.py --sources-only
stage=$(mktemp -d)
python3 -I -B -W error -u verify.py --jobs 2 --out "$stage/all"
python3 -I -B -W error audit_build.py "$stage/all"
python3 -I -B -W error negative.py "$stage/all"
python3 -I -B -W error check_plane.py
python3 -I -B -W error check_links.py
```

Other choices for the long command are as follows.

* With `--got-objects DIR` the builder reuses only the historical
  sources and objects. Add `--build-inputs-only` to stop after the
  2,324 upstream modules. With `--input-objects DIR` it reuses exactly
  these upstream modules and compiles **all** local files.
  Each reused module needs its matching `.lean` and `.olean` at the
  module path in `DIR`. The builder copies the object after comparing
  the source. Use only trusted objects. The source check by itself
  cannot establish the provenance of a binary.
* `python3 -I -B -W error -u verify.py --replay-only "$stage/all"`
  repeats the kernel check on a retained build, rewriting its driver,
  roster and kernel log. It skips recompilation of the local files.
  `--sources-only` checks the inventory and pins alone.
* [audit_build.py](audit_build.py) independently recounts local
  declarations and checks a retained record. A passing log check
  alone supplies no proof that Lean ran. [negative.py](negative.py)
  changes one file at a time in a separate tree, including axiom
  reports, staged modules, the driver and the replay counts. Neither
  checker replaces the actual kernel run.

## What ran

The reported joint run used `--input-objects` with source-matched
upstream objects and the freshly built energy import, plus the two
audits, source check and both algebra scripts above. Local compilation
used `--trust=0`, one Lean thread per module, warnings as errors and
two compilation jobs. Each module asks about its own declarations.
A second process imports only [Result.lean](Result.lean) and asks
about the entire list. Early development with a wider import set
hid a missing import of [EmptyState](EmptyState.lean) in
[Excitations](Excitations.lean). The standalone builds include the
explicit import.

The kernel pass recompiles `GoT.Defs` and `GoT.Stmt.Root` separately
and compares the two objects. It extends the pinned GoT driver
with checks of module, name and kind for each local root and of the
types of `verified`, `finite_bound` and `twist_bound`. In particular the
last one must end in the imported `LatticeDag.Energy.TwistBound` for
the same family and disk, under `LocalBounds`. The driver checks the
reachable proof dependencies, including the historical GoT theorem.
Lean and the built standard and third-party libraries form part of
the trust base. This replay makes no identification between a
formal definition and the intended physics. That needs scope review.

| Check | Observed |
|---|---|
| Project sources and project import edges | 2,488 and 4,376 |
| Local files and declarations | 164 and 828 |
| Kinds | 589 theorems, 202 definitions, 23 abbreviations, 14 structures |
| Both sets of 828 axiom reports | 779 with the three standard axioms, 28 with `propext` only, 3 with `propext` and `Quot.sound`, 18 empty |
| Kernel | 10,432 modules overall, 73,239 constants, accepted `GoT.gapOfTheory` and all local roots |
| Negative controls | 29 rejected changes |

SHA-256 values for comparison with a separate run follow.

| Item | Digest |
|---|---|
| Upstream graph and sources | `df9c18dcbd308165cfd734aa0c31c28f8db50671aea4b0de225d59215f09be25` |
| `manifest.json` | `9a7040e695ed253b70228cb656ef3da4b0223f097f2c13d1d8054a7885108c37` |
| `roots.txt` | `b4903e8fe697eaea2a58bfdbf6cb4439f6e321ad14c670e0577ac803f23d69e2` |
| `Replay.lean` | `46ef39bff256517fc0d72086dffb702ec83e12dc345f9990b0ffee58590d0255` |
| `readings.json` | `d3b3a3b171b96be59a156abb242d881916f28bef03b1477b2ed232c8fef91385` |

## Independent algebra controls

[check_plane.py](check_plane.py) works with two sites and one
color, eight modes in total. It compares exterior minors of a
one-particle exponential to evolution of a matrix on the half
space. It also tests joint Gram matrices. All 360 complex readings
and 20 Gram tests passed at tolerance $5\cdot 10^{-10}$.
The largest discrepancy was $3.55\cdot10^{-15}$, the smallest
reported eigenvalue $-6.54\cdot10^{-16}$. Changing the mass or spin
seam changed sample values by up to 4.78 and 0.458 respectively.
Individual readings had imaginary parts as large as 0.0804.

[check_links.py](check_links.py) tests the actual $4^4$ geometry
using binary tetrahedral links. Exact checks covered 64 combinations
of axis and seam, 98,304 plaquettes and 65,536 forward blocks.
The three sensitivity counts for dropping the color twist, changing
the spin sign and seeing color mixing were 1,416, 2,048 and 43,984.
These finite tests probe sign and orientation errors. Neither one
estimates the error of removing the auxiliary evolution.
