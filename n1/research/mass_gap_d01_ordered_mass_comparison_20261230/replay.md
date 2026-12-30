# Replaying both mass comparisons

The public file is [positive/Result.lean](positive/Result.lean).
It imports [Result.lean](Result.lean). The two claims state
their assumptions in full.

## Reproduce

Use a checkout with both pinned commits, Python 3.11 or later,
Git and Lean 4.19.0, commit `6caaee842e94`. Build the locked Lake
dependencies of `../mass_gap_formal_20261227`, including
`Mathlib.olean`. Mathlib is at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Run from the directory of this note. The output path must be new.

```sh
python3 -I -B -W error verify.py --sources-only
out=$(mktemp -d)/build
python3 -I -B -W error -u verify.py --jobs 2 --out "$out"
python3 -I -B -W error audit_build.py "$out"
python3 -I -B -W error negative.py "$out"
```

This rebuilds all project objects. It takes hours. With
`--got-objects PATH` only the 2,107 historical modules are taken
from an earlier run. With `--input-objects PATH` all 2,337
dependencies are taken from a run with matching inputs.
The latter may be prepared with `--build-inputs-only --out PATH`.
The build records every reuse in `reused.txt`. The verifier
checks the sources byte for byte and replays the proof closure
in all modes. `--replay-only PATH` repeats the kernel step on an
existing output, after comparing the staged sources and manifest.

## What was checked

[inputs.py](inputs.py) reads tracked Git objects from
[the historical proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
and [the ordered graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered).
The latter contributes the 230 paths in [inputs.tsv](inputs.tsv).
The graph of project imports must close, be acyclic and have
no unused files. The aggregate input digest is
`ce9defb182bbf37b797352cb7095566c47afb1d61c8d50650fc738637bca68f0`.
The tree after [#2019](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2019) still has those inputs.
At `223014839` one explanatory comment on `EuclideanWardO` in
`Ordered/Large.lean` has changed. We retain the pinned revision.

[verify.py](verify.py) builds in a separate directory with a
restricted Lean path. Each new module is compiled with
`-j1 --trust=0 -DwarningAsError=true`. There is a
`#print axioms` for each named definition, structure, abbreviation
and theorem. A joint query made by importing only
`PositiveMass.Result` must give the same answers. The checker
rebuilds the two historical statement modules in isolation and
requires identical objects.

The driver extends the pinned
[Replay.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/Replay.lean)
with every named local declaration as a root. It checks module
origins and declaration kinds, both wrapper types, the ordered
comparison's exact input and conclusion and the two equivalences
with `Final` and `FinalAE`. The kernel starts empty and rechecks
the transitive dependency closure, including the historical
`GoT.gapOfTheory` and its statement. Each accepted declaration
is compared with the input. Native reduction hooks and axioms
outside the standard three are rejected.

[audit_build.py](audit_build.py) independently recounts the
source inventory, objects, imports, named declarations and both
sets of reports. It checks exact hashes and the replay log.
It is a check on a retained build. Use the kernel replay to
validate proofs. [negative.py](negative.py) changes one file
at a time in a temporary copy and checks that the audit fails.
It never modifies the retained build.

## Author's runs on 30 December 2026 UTC

The input-object run used the following commands with local
paths abbreviated. The historical input was also rebuilt from
source with the pinned historical verifier.

```sh
python3 -I -B -W error -u verify.py --jobs 2 --input-objects "$inputs" --out "$out"
python3 -I -B -W error audit_build.py "$out"
python3 -I -B -W error negative.py "$out"
```

```text
2432 source files and objects, 4293 imports
95 local modules, 512 items (370 theorems, 128 definitions, 9 structures, 5 abbreviations)
2337 staged inputs
replay: 2432 project modules, 10376 in all; 76374 constants
replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms #[propext, Classical.choice, Quot.sound]
PASS PositiveMass.verified : PositiveMass.Claim and 512 local roots
PASS rejected 17 mutations
```

One local declaration uses no axioms and 511 report the standard
three. The isolated historical build compiled 2,107 project modules
and replayed 71,202 constants in 10,051 modules. Each of its
2,107 source files and 2,107 objects matched the staged inputs.

| Artifact | SHA-256 |
|---|---|
| Manifest with both comparisons | `ef372acc1712d975b2810b774fb4b6a719d881afef546e1c12250b814157d0e9` |
| Kernel driver | `718f2636cecb7cb008d606b8840c4032b0dc6c7e98f7bca553296ba86d6ff09b` |
| Roots | `6f5a4bbc20488c4ad2ed9000812fa86d2beb0ded164835c6de3052a53b586957` |
| Reports | `f6731c91153f76b697c526f6b7d595d36cf96147ba7c4ef582fe979e524ce205` |

### Development checks

The ordered part first passed on its own. For the joint build
one auxiliary file was missing its direct import. We added that
import and rebuilt the full local graph. The result above includes
both families and the transport of the limiting data.
The checks certify the stated implications. The
[fixed-mass estimates](estimates.md) and the existence of an
unconditional lattice witness remain open.
