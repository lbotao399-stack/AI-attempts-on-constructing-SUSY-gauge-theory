# Reproducing the reduction

Use Python 3.10 or later and Lean 4.19.0
(`6caaee842e94`), with the libraries built from the
[adjacent XuGap lock](../mass_gap_formal_20261227/lake-manifest.json).
This includes `Mathlib.olean`. The kernel replay is a
large single process. Allow ample memory even at one
build job. The verifier writes the output directory
from scratch and refuses a pre-existing one.

## Source scope

[inputs.py](inputs.py) uses Git objects at two fixed
revisions, independently of the checked-out versions
of these trees.

* [GoT and its complete inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
  are taken at `3eff9b49f71c7342e4506a3a77fe5f5326bd45fb`
  following [the historical replay instructions](../gap_of_theory_20261227/ROOT_PINNED_HISTORICAL_SCOPE.md).
  This includes the original lock of the upstream
  native point-transfer proof. It does not mix in
  later patched files at the same paths.
* [The draft lattice graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Root.lean) and
  [the statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Final.lean) use
  `99e6d7ae646e67eaa47b7527776f901be300a7b6`.
  This is an input from [#1862](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1862).
  The graph is still on a separate branch. [dag.tsv](dag.tsv) identifies 235 additional
  project modules there. The revision with
  `OneMap.Renorm.atZero` matters.

A shallow or single-branch checkout may need the two
histories. For example, while the PR references are
available, fetch `refs/pull/1529/head` and
`refs/pull/1862/head` from the original repository.
Check the commits with `git cat-file -t`. Each source
record includes its revision, path, blob ID and SHA-256.
The combined graph must be acyclic, have all imports
accounted for, and be exactly reachable from
[Conclusion](Conclusion.lean).

## Commands

From this research directory run the two inexpensive
checks, then the full command to build everything and
retain the result. Replace the output path by a free
location on the machine.

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 2 --out /tmp/mass-lift
python3 -I -B -W error audit_build.py /tmp/mass-lift
```

[verify.py](verify.py) uses `lean -j1 --trust=0`. New
modules also use `-DwarningAsError=true`. The 121 local
files declare 463 theorems, 167 definitions, 11
abbreviations, 11 structures and one inductive type.
Each gets a query in its defining file and one in a
fresh client of `MassLift.Conclusion`. Both maps of
653 reports must agree, with no extra diagnostics and
axioms contained in `propext`, `Classical.choice` and
`Quot.sound`. [audit_build.py](audit_build.py)
independently checks source bytes, inventories,
individual reports and joint reports in the retained
directory. An existing build can be replayed with
`verify.py --replay-only /tmp/mass-lift`.

The last step of the verifier recompiles `GoT.Defs`
and `GoT.Stmt.Root` separately and checks the object
bytes. It extends the pinned
[kernel replay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/Replay.lean)
by three checked substitutions in `program`. This
switches the import root, adds all 653 local roots
and verifies the declaration kind and literal type
of `MassLift.reduced : MassLift.Claim`. The original
checks on `GoT.gapOfTheory : GoT.Stmt.Root` remain.
The driver checks module origins and replays the
dependency closure of the roots into an empty kernel
environment. It rejects unapproved axioms, unsafe
or partial constants and native evaluation in that
closure. This is a second use of Lean's own kernel.
The lattice statement remains the one in the pinned
sources. Its physical interpretation and the premises
of [Claim](Conclusion.lean) still require examination.

## Execution record

The first run used two staged builds. The historical
input set contained 1,901 previously compiled upstream
objects with identical sources and 206 freshly
compiled GoT objects. The following commands
then compiled the additional 235 inputs and all
121 local modules with original imports.

```sh
python3 -I -B -W error -u verify.py --build-inputs-only \
  --got-objects /workspace/scratch/mz-objects --jobs 2 \
  --out /workspace/scratch/mz-native
python3 -I -B -W error -u verify.py \
  --input-objects /workspace/scratch/mz-native --jobs 2 \
  --out /workspace/scratch/mz-full
python3 -I -B -W error audit_build.py /workspace/scratch/mz-full
```

Object reuse requires corresponding source files with
matching bytes. The source check alone cannot establish which
bytes the compiler read. The kernel
replay is still run. Use the full command above to
avoid relying on a supplied build.

| Item | SHA-256 |
| --- | --- |
| 2,107 historical source records and graph | `a824e79d003c31c7e7e6d97ec9757183b0876c7bc9c8a6e47626d1837449c2cd` |
| 235 additional records and graph | `2919ed7edb588afb8eb3814c141450623a635c78705b1c9c87efe1663d5edde0` |
| Combined 2,342 inputs | `c27629469ed58e25752cffc1d1452d775cbb49beac84799512fd4d717c0ca09c` |
| Full manifest, 2,463 modules and 4,376 import edges | `0497a49dd4a64899bab8fed406666c821b8e676f2012209bf05d77b1d40da6cd` |
| 653 reports | `5b2224616664cb768153cd237eeb94783815f1acea64214afc5a61e6357c7c20` |
| Generated kernel driver | `b10b97d1b3921e9541cae676c65c0c87bbabf793118381aaeb3a1ecc2156d007` |

The staged run finished on 30 December 2026 UTC with exit
code zero. The two standalone statement objects matched.
The kernel replay printed

```text
replay: 2463 project modules, 10407 in all; 79525 constants
replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms #[propext, Classical.choice, Quot.sound]
PASS MassLift.reduced : MassLift.Claim and 653 local roots
```

The separate report audit also exited zero. Three declarations
have empty reports, two use only `propext`, four use
`propext` and `Quot.sound`, and 644 use all three
permitted axioms.

## Finite checks

[check_exact.py](check_exact.py) passed 10,203 exact
checks in 65 groups. The program uses rational and
complex rational arithmetic. It checks ordered
subword expansion in a noncommutative algebra,
zero denominators, exterior signs, color projection,
free first jets, six-probe recovery, reflection
and reversed masks, simultaneous averages, the
four-dimensional partition, phase choice, separation
and volume accounting. Adverse examples include a
missing direction with five readings, small changes
of singular systems with separated preimages, an
incorrect conjugation and the unbounded matrix in
[reflection](reflection.md). These finite tests are
independent illustrations. They establish no uniform
estimate in a continuum or period limit.
