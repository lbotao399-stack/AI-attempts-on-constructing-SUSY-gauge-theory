# Lean proof: port of a chiral gauge theory proof to SU(2) with an adjoint fermion

N = 1 supersymmetric SU(2) Yang–Mills theory is SU(2) gauge theory with one
left-handed Weyl fermion in the adjoint representation. OpenAI's published Lean
proof treats SU(5) with one left-handed Weyl fermion in three copies of
10 ⊕ 5̄. The two have the same structure, so this directory changes the group and
the matter in that proof and repairs what breaks.

**State: incomplete.** The representation, the pairing, the group constants, the
lattice matter field and the index theorem below compile. The full theorem does
not yet.

`YM.CF.Index.Section.index_mod_four` (in `overlay/YM/CF/Index/`) proves that the
rank of the adjoint chiral projector is the same modulo four for every
admissible gauge field. It uses only Lean's three standard axioms. It makes the
rotation λ → iλ an exact symmetry of the lattice measure, and that symmetry
forbids the gluino mass.

## The target

`Paper.SuperYangMills` in [`Target.lean`](overlay/Paper/Target.lean) states the
final theorem. It is a definition: the theorem is not proved yet. The statement
uses only Mathlib and the 60 definitions listed in the
[dictionary](../paper/dictionary.md), none of which come from the ported proof.
[`TargetTests.lean`](overlay/Paper/TargetTests.lean) tests the definitions.

## What is here

| Path | Content |
|---|---|
| `upstream.json` | the pinned upstream commit, Lean and Mathlib versions |
| `overlay/` | files that are mostly new |
| `edits/` | changes inside files that are mostly upstream |
| `port.py` | assembles the project, or records the changes of a project tree |
| `setup.sh` | installs the pinned Lean and assembles the project in one command |
| `Statement.lean` | lists every definition that the target theorem uses |
| `receipt.py` | compiles the finished steps and the target, and records the result |
| `check.sh` | compiles chosen modules of that project and prints the errors |

The upstream repository has no licence, so its text is not copied here. To read
the changes, assemble the project and compare:

```sh
sh formal/setup.sh /tmp/work
diff -r /tmp/work/upstream /tmp/work/project
sh formal/check.sh /tmp/work YM.CF.Index.Mod4
```

## What changes

| | SU(5), three 10 ⊕ 5̄ | SU(2), adjoint |
|---|---|---|
| Matter components | 45 | 3 |
| Tr over matter of X² | 12 Tr X² | 4 Tr X² |
| Pairing in the Wilson term | depends on a unit vector field | constant, since the adjoint is real |
| Center | acts faithfully on matter | acts trivially |

The last line is the real difference. Three arguments use the faithful action of
the center and need a new proof here:

1. **No mass term.** For SU(5) the center forbids a fermion mass on every gauge
   field. Here the invariant mass exists, and only the order-four chiral
   rotation excludes it.
2. **Flat backgrounds.** For SU(5) a center shift moves a flat background away
   from fermion zero modes. Here it cannot. `YM.CF.Sods.clears` now says when a
   background is harmless: one Wilson line around the torus has adjoint trace at
   least -3/4. **Open:** a fixed share of the gauge weight must satisfy this.
   `YM.CF.Toron.loop_average` proves it for weights that are products over
   plaquettes. The blocked action also has a nonlocal quadratic term of order
   1/g², so that theorem does not apply to it.
3. **Center sectors.** For SU(5) the matter suppresses the sectors with a
   center twist. Here the center symmetry is exact and the sectors have equal
   weight.

Three smaller places also use the SU(5) matter: the tests in
`YM.SU5.Selected.Cor.Rubric`, `YM.SU5.FiniteGaugeData.Pannier.Centrist` and
`YM.SU5.FiniteGaugeData.Signal.Trumpet` detect one fermion by its center charge
(replacement: the average over `YM.CF.SU.tetra`), and
`YM.CF.Continuum.Needle` uses a background with one light fermion mode, where
the adjoint has two.

Supersymmetry is a further part; nothing upstream corresponds to it.
