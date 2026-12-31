# Lean proof: port of a chiral gauge theory proof to SU(2) with an adjoint fermion

N = 1 supersymmetric SU(2) Yang–Mills theory is SU(2) gauge theory with one
left-handed Weyl fermion in the adjoint representation. OpenAI's published Lean
proof treats SU(5) with one left-handed Weyl fermion in three copies of
10 ⊕ 5̄. The two have the same structure, so this directory changes the group and
the matter in that proof and repairs what breaks.

**State: incomplete.** Steps 01 to 04, 06 to 13 and 24 of the [article](../paper/main.pdf)
are theorems in `overlay/Paper/StepNN.lean`, with Lean's three standard axioms only.
`receipt.json` records which of them the plain compiler has checked. The full theorem is
not proved yet.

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
| Pairing in the Wilson term | depends on a unit vector field | constant is possible, since the adjoint is real; see 3 below |
| Center | acts faithfully on matter | acts trivially |

The last line is the real difference. Three arguments use the faithful action of
the center and need a new proof here:

1. **No mass term.** For SU(5) the center forbids a fermion mass on every gauge
   field. Here the invariant mass exists, and only the order-four chiral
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

   Taking `δ` as a small power of `1/(n β θ²)` costs nothing. The resulting share is
   not constant, but it is much larger than every error term. The constant share is
   replaced in the modules that use it. **Still open:** some of these modules do not
   compile yet.
3. **Reflection positivity.** Upstream's positivity is exact because the pairing in
   its Wilson term depends on a random unit vector. The constant adjoint pairing has
   no such vector, and with it the positivity statement `ExactTop` is false. *Plan:*
   embed the adjoint in sixteen Weyl fields. The three adjoint fields are the only
   ones that couple to the gauge field; the thirteen others are free. A pairing of all
   sixteen can depend on two unit vectors, and then upstream's proof of positivity
   applies. The pairing is constructed. It is gauge covariant, symmetric, unitary with
   determinant one, smooth, covariant under charge conjugation and under signed
   permutations of the spectators. All its values are unitarily congruent, so the free
   theory does not see the vectors. The law of the vectors and all weights are invariant
   under these symmetries.
   **Open:** the block flow with this pairing is being compiled, module by module.
   With the constant pairing all of `YM/SU5` compiles: the cutoff limit, infinite volume,
   reconstruction and vacuum sectors. Positivity there rests on the placeholder below.

   **Placeholder.** Until then `ExactTop` is an axiom, named `exactTop_missing`. Any
   theorem that uses it proves nothing about the physical theory, and none is counted.
   The receipt lists the axioms of every step; none of the steps above uses it.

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

Other places detect one fermion by its center charge. Two replacements are used. The
sum over the four rotations `YM.CF.SU.tetra` annihilates every adjoint vector. And each
basis vector of the adjoint is reversed by a half-turn of order four, so
`YM.SU5.Assay.TwoColor` splits a gauge-invariant pair of fermions into products of two
factors that a half-turn reverses. Tests of single terms, such as the factorization test in
`YM.SU5.Selected.Cor.Rubric`, are not needed for `Paper.SuperYangMills` and were removed.

Supersymmetry (steps 24 to 30) is a further part; nothing upstream corresponds to it.
Its least standard point is the vacuum energy in step 30. The plan is to compare the
partition function with that of a torus with a center flux and a periodic gluino, on
the same lattice and at the same bare coupling. The twisted one has vacuum energy zero
by supersymmetry, and reflection positivity bounds it by the untwisted one.
