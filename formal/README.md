# Checking the SU(2) construction in Lean

The gluino in four-dimensional N = 1 Yang–Mills theory is one Weyl
fermion in the adjoint, equivalently a Majorana field. The November
chiral SU(5) construction uses three copies of 10 ⊕ 5̄. This directory
assembles a project from the [pinned SU(5) sources](upstream.json),
the changes to those sources and the new SU(2) proofs.

**The target is open.** The [receipt](receipt.json) covers Steps
01–04, 06, 07, 11 and 24 in the [status table](../paper/STATUS.md).
See [how to replay all eight proofs in two kernels](../paper/verification.md)
and [which November inputs occur in Step 2](../paper/november.md#how-to-replay-the-proof).

[Flow.lean](overlay/Paper/Flow.lean) and the files for Steps 08–10,
12 and 13 treat a different weight. Compare the hard threshold and
filled vector in `bareDensity` with the smooth plaquette cutoff and
Berezin integral in [Target.lean](overlay/Paper/Target.lean).
The [initial projection](overlay/Paper/ColorBasis.lean) fills positive
modes. See the [correction to the article](../paper/occupied.md).
[The ordered source identity](overlay/Paper/ConeWord.lean) keeps
the target gauge weight. The [sharp version](overlay/Paper/HardRoof.lean)
keeps the closed plaquette set of the flow, including its boundary.
The [earlier build](../paper/reviews/40d-unchanged-closure-revalidation.md)
did not verify the five ports.

[PlaquettePrice](overlay/Paper/PlaquettePrice.lean) computes the
fourth derivative used in the port. [GaugeTransfer](overlay/Paper/GaugeTransfer.lean)
compares the two normalized integrals at fixed spacing.
[TraceShift](overlay/Paper/TraceShift.lean) matches the quadratic
coefficients. [SupportLimit](overlay/Paper/SupportLimit.lean)
exhibits a test of the full gauge laws whose expectations separate.
See [the calculation](../paper/gauge-weights.md) and [its scope](../paper/support.md).
[ReadWeights](overlay/Paper/ReadWeights.lean) integrates out all links
other than the ten matrices per site used by the sources. The
[remaining weight](../paper/readings.md) still has a divergent
normalized second moment on the specified mesh.

[Step 4](overlay/Paper/Step04.lean) uses a period divisible by $2B$,
a sufficiently large $B$ and a small plaquette cap depending on $B$.
The index is a multiple of four. The angle $\pi/2$ in the
[original field rotation](../paper/sources.md#axial-rotation) has
generator $\gamma_5(1-D)$. On the doubled field the rotation is
$\mathrm i^{\gamma_5}$. [Step 11](overlay/Paper/Step11.lean) excludes
the equal-chirality quadratic coefficient from the weight, and from its
interaction when a logarithm exists. The [all-period proof](../paper/index-four.md)
uses a different construction and the explicit cap $2^{-30}$.

For [small singular values](../paper/low-modes.md), start with
[the two pointwise bounds](overlay/Paper/LowModes.lean) and the
[trace of the massive inverse square](overlay/Paper/Valence.lean).
The mass enters the observable only. [The common free limit](../paper/valence.md)
uses a separate written argument.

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
| `check.sh` | compiles chosen modules and preserves the compiler exit status |
| `one.sh` | recompiles a single module with its imports already built |
| `tools/` | a plugin that compiles the ported files about ten times faster |

The upstream repository has no licence, so its text is not copied here. To read
the changes, assemble the project and compare:

```sh
sh formal/setup.sh /tmp/work
diff -r /tmp/work/upstream /tmp/work/project
sh formal/check.sh /tmp/work YM.CF.Index.Mod4
```

Both commands use [the same diagnostic filter](compile.py). A compiler
failure, timeout, panic or admitted proof fails the command. The single
module command writes a fresh object before replacing the previous
one. [Negative controls](../paper/test_compile.py) exercise quiet failures
and old build products. Neither command issues a proof receipt.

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

   The lower bound for this share must dominate the errors in the
   same estimates, with a common choice of `δ`. This comparison lies
   outside the receipt.
3. **Reflection positivity.** The chiral construction uses a random unit
   vector in the Wilson pairing. For a constant adjoint pairing the
   finite fifth direction generates a mass. The [calculation of the
   crossing terms](../paper/reflection.md) explains both the role of
   finite length and the scalar left by [projection](../paper/fock.md).
   [One proposal](../n1/research/overlap_adjoint_20261205/overlap_gram_pair_dec25.md)
   tunes an auxiliary mass along a second flow. Another embeds the
   three adjoint components in sixteen Weyl fields. Only the three
   adjoint components couple to the gauge field. The proposed pairing
   uses two unit vectors. A symmetry of the pairing alone would still
   require controlling the interacting flow and eliminating the thirteen
   spectators in every normalized observable.

   **False assumption.** The [positivity file](overlay/YM/SU5/FiniteGaugeData/LocalLimit/Positivity.lean)
   declares `YM.CF.Py.Rate.exactTop_missing` and installs it as an
   instance of `ExactTop`. It identifies the bare density with a
   finite-length comparison. The [empty and reference coefficients](../paper/finite-column.md)
   cannot both match, even allowing an arbitrary scalar. This is a
   statement about the adjoint port. The November pairing varies
   with the frame.
   Importing the file and using the axiom are different questions.
   Every theorem that depends on this axiom is excluded from the
   receipt. A proof with `[ExactTop]` as a hypothesis also needs an
   independent construction of the instance. The [header check](../paper/check_imports.py)
   finds no path from the selected files to this instance. The
   [finite reflection test](../paper/reflection-test.md) concerns
   the link algebra at a fixed period. Step 5 requires an estimate
   along refinement for fixed physical insertions.

Upstream also proves a lower bound for the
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
