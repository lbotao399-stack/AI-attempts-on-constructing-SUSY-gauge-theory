# Checking the SU(2) construction in Lean

The gluino in four-dimensional N = 1 Yang–Mills theory is one Weyl
fermion in the adjoint, equivalently a Majorana field. The November
chiral SU(5) construction uses three copies of 10 ⊕ 5̄. This directory
assembles a project from the [pinned SU(5) sources](upstream.json),
the changes to those sources and the new SU(2) proofs.

**The target is open.** The [receipt](receipt.json) covers Steps
01–04, 06, 07, 11 and 24 in the [status table](../paper/STATUS.md).
Read the [replay instructions](../paper/november.md#how-to-replay-the-proof)
for the gap and locality arguments used in Step 2.

[Flow.lean](overlay/Paper/Flow.lean) and the files for Steps 08–10,
12 and 13 treat a different weight. Compare the hard threshold and
filled vector in `bareDensity` with the smooth plaquette cutoff and
Berezin integral in [Target.lean](overlay/Paper/Target.lean).
The [attempted build](../paper/reviews/40d-unchanged-closure-revalidation.md)
did not verify the five ports. Even a successful build would still
require comparing the two field integrals with sources.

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
| `tools/` | a plugin that compiles the ported files about ten times faster |

The upstream repository has no licence, so its text is not copied here. To read
the changes, assemble the project and compare:

```sh
sh formal/setup.sh /tmp/work
diff -r /tmp/work/upstream /tmp/work/project
sh formal/check.sh /tmp/work YM.CF.Index.Mod4
```

The ported files declare long lists of variables and many local notations. Lean
elaborates the whole list again for each of them, which takes most of the time.
`tools/FastVar.lean` is a compiler plugin that checks the list once before each
declaration. The kernel checks the same theorems: for `YM.CF.Coal.Jet` all
types and proofs agree with those of the plain compiler (33 seconds instead of
310). It serves development only. The receipt uses the plain compiler.

```sh
cd formal/tools
lean -c FastVar.c -o FastVar.olean FastVar.lean
leanc -shared -fPIC -DLEAN_EXPORTING -O2 -o FastVar.so FastVar.c
lean --plugin=./FastVar.so FILE.lean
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
   field. Here an invariant mass exists. The order-four chiral
   rotation excludes it.
2. **Flat backgrounds.** For SU(5) a center shift moves a flat background away
   from fermion zero modes. Here it cannot. `YM.CF.Sods.clears` now says when a
   background is harmless: one Wilson line around the torus has adjoint trace at
   least -3/4. A sufficient share of the weight of `YM.RG.PathData.principal`
   must satisfy this. `YM.CF.Toron.loop_average` proves it for weights that are
   products over plaquettes. `principal` has a nonlocal term and needs a map.
   Multiply the links that cross one hyperplane by a rotation of size `δ`
   along the traceless part of a Wilson line that lies in the hyperplane. Proved in
   `YM/CF/Toron/`, for weights whose action changes by at most 1 under this map:
   - the map preserves the Haar measure (`shift_preserves`) and changes the action by
     at most a constant times `n⁵ β θ² δ` if all plaquettes are smaller than `θ`
     (`shift_near`, `Near.channels`);
   - after the map, one of two Wilson lines is at distance `δ/2` from the harmful
     value (`shift_good`), so such fields carry a quarter of the weight, up to a factor 2 in `θ` (`share`);
   - a flat background near such a field is itself at distance `δ/2` (`good_medal`),
     and its fermion factor is at least a power of `δ` (`amplitude`).

   To apply this argument one must compare the resulting lower
   bound for the share with each error term at the chosen value of
   `δ`. The receipt does not cover this comparison.
3. **No mass term and reflection positivity.** Upstream writes the overlap operator as
   the limit of a transfer matrix in a fifth direction and stops at a finite length `T`.
   Reflection positivity is exact at finite `T`, and for SU(5) the center protects the
   chiral symmetry. Here the finite length leaves a gluino mass of order `e^(-cT)`, and
   the fourfold symmetry is exact only at `T = ∞`. Each block step multiplies this mass
   by three. Upstream's `T` grows like the square of the logarithm of the inverse
   coupling, and `e^(-cT)` is then too large after all steps. **Open in Lean.** *Plan*, as in the
   project's [notes on the paired integral](../n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md):
   - the flow of the physical theory uses `T = ∞`, where every term is neutral
     (`YM.CF.Scree.Neutral`); this part is what `overlay/` and `edits/` contain;
   - reflection positivity comes from a second theory with finite `T` and an explicit
     mass term. The term is local in time, so positivity stays exact
     ([plane note](../n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md));
   - the block step is extended to interactions that contain the mass term with
     coefficient `v`. The step multiplies `v` by the scale factor, and it contracts the
     rest of the non-neutral part, since that part has dimension above four
     ([pair note](../n1/research/overlap_adjoint_20261205/overlap_gram_pair_dec25.md));
   - the bare value of `v` is chosen by the intermediate value theorem so that the mass
     vanishes at the end. The two theories then differ by a power of the running coupling.

   **Placeholder.** Until this second theory exists, the modules that use exact positivity
   assume it: the class `ExactTop` in `YM/CF/Vp929/Ledger/Year.lean`. It has no instance,
   and exact physical positivity has not been established. A theorem with
   `[ExactTop]` is conditional and is excluded from the receipt. Only the modules that use positivity mention the class. The
   flow of the coupling and the cutoff limit at a fixed period do not depend on it.

A third place turned out not to matter. Upstream also proves a lower bound for the
partition function with a constant color field (`YM.CF.BPress`, `YM.CF.BProof`), where
the center of SU(5) suppresses walls between vacua. That statement is false for the
adjoint, but the final theorem does not use it: the bound it needs comes from
`YM.CF.Buffered`. This part is no longer imported, except for some general lemmas.

The target needs less than upstream proves. `unused.txt` lists modules that it does not
use; only their import lines are kept.

`YM/SU5/Relativistic` uses gauge-invariant products of five fermions, one for each color
of the 5̄. Here they are products of the three colors of the adjoint. These are also
invariant, since the adjoint has determinant one, and also odd.

Two smaller places also use the SU(5) matter: `YM.SU5.FiniteGaugeData.Pannier.Centrist`
and `YM.SU5.FiniteGaugeData.Signal.Trumpet` detect one fermion by its center charge.
The replacement is the average over `YM.CF.SU.tetra`. Tests of single terms, such as
the factorization test in `YM.SU5.Selected.Cor.Rubric`, are not needed for
`Paper.SuperYangMills` and were removed.

Supersymmetry (steps 24 to 30) is a further part; nothing upstream corresponds to it.
Its least standard point is the vacuum energy in step 30. The plan is to compare the
partition function with that of a torus with a center flux and a periodic gluino, on
the same lattice and at the same bare coupling. The twisted one has vacuum energy zero
by supersymmetry, and reflection positivity bounds it by the untwisted one.
