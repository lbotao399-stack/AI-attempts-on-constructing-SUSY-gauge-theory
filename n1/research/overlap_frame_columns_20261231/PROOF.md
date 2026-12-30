# Proof and audit guide

All declarations added here are in `FrameRotation`. The quickest route is
to read [the six frame statements](FstClaim.lean), [their proofs](FstProof.lean),
[the quarter-turn inputs](QtfInputs.lean) and [the interval statements](QtfTargets.lean).

## Exact rotations from limits

Fix a weight, a finite-dimensional representation ρ on V with regular
matrix coefficients and isomorphisms Jᵢ from V to W. Write Rᵢ(g) for
Jᵢ ρ(g) Jᵢ⁻¹. The limiting operators A(g) need no group law as a
hypothesis of [`exact_transport`](TrmIso.lean).

1. For conjugation on End(V), [finite-dimensional duality](AvFinite.lean)
   expresses the normalized mean on its matrix coefficients by one finite
   weighted sum of evaluations. [Polynomiality](AvPolynomial.lean) justifies
   the mean and [unitary density](AvProjection.lean) extends commutation to
   the full complex group. The resulting map C takes 1 to 1 and C(L)
   commutes with every ρ(g). The coefficients can be complex.
2. With these same weights form Dᵢⱼ = Σ a(g) Rᵢ(g⁻¹) Rⱼ(g).
   Conjugating the preceding identity across two frames gives
   [Dᵢⱼ Rⱼ(u) = Rᵢ(u) Dᵢⱼ and Dᵢᵢ = 1](TrmPair.lean).
   Fix i and let j tend to infinity. The resulting Dᵢ intertwines A
   with Rᵢ. The diagonal identity and joint convergence give
   [Dᵢ → 1 on vectors](TrmLimit.lean). The images of a finite basis
   are eventually independent, so Dᵢ⁻¹ Jᵢ works for some i.
3. To test convergence itself, consider the pair (ρ(g), freeM.rot(g))
   in the product of the two endomorphism spaces. The entries of the
   second action are polynomial by [spinor substitution](PlySpin.lean)
   and [the letter construction](PlyLetters.lean). A functional vanishing
   on unitary pairs vanishes everywhere by [density](UsCompact.lean).
   [Choose a finite spanning subset](UsSelect.lean) there.
   The product space has dimension 2d² when the two spaces have dimension
   d. [Reconstruction](UsRebuild.lean) uses the same coefficients for
   both actions. Separate spanning sets without this compatibility would
   not justify taking limits.

## Charges and sizes

[Fixed columns](FixfBasis.lean) give limits on every convergent sequence
of arguments after every cofinal change of index by finite expansion in
a basis. At weight seven a nonzero charge image forces [eventual
nonvanishing](FixfCharge.lean) of cᵢ. One such index already gives
the range assertion on the entire filtered space. [Replace zeros by
one](FixfRescale.lean) and apply [the original moving-vector tests](FixfRecover.lean).
This leaves the scales and all Jᵢ unchanged. The final equivalence is
between existence statements. The original cᵢ may vanish at early indices.

[Growth](GthTop.lean) uses the basis pulled back by J₀ for the upper
estimate. For the other estimate take the image of the annihilator of
the lower space under restriction to the next space. Use a basis of
that image and one of the next free space. A [finite operator bound](GthBounds.lean)
and [linear extension](GthFull.lean) recover the original norm factor,
including when a test space has dimension zero.

## The shell

For each fixed admissible (m,a,b,n,g,S), transport three subspaces to
the free coordinates by Jᵢ at their respective weights. They are the
line spanned by the barred variation of S, the kernel of the barred
variation, and the variations of fields of weight at most n. The
[definition](AftShell.lean) keeps the degree relation, homogeneity,
parity, nonvanishing and scale-ratio requirement. With orthogonal
projections Pᵢ, Qᵢ, Rᵢ onto the transported spaces, the tested form is

~~~text
(x,y) ↦ (1 − Rᵢ) br(g)(Pᵢ x, Qᵢ y).
~~~

Convergence to zero on all basis pairs gives convergence along moving
arguments by [finite bilinear expansion](ShcMatrix.lean). Projecting to
the target variations then supplies an approximant and the original
labels are recovered by [lifting](ShcSub.lean). Conversely, along
every subsequence, the two projected basis vectors admit a common
convergent further subsequence by boundedness and finite dimensionality.
The original shell property forces the residual to vanish there. The
[subsequence test](ShcTests.lean) and [translation back to the shell](ShcOriginal.lean)
prove the converse. No convergence of the subspaces themselves is assumed.

## Programme and intervals

[`lists`](FstLists.lean) is an equivalence of the three lists before
the quarter-turn change. [`shifted_interval` and `shifted_massless`](FstEnd.lean)
use [`ScalarEstimates.strong`](../reconstruction_leaves_20261230/Recon/Compose/ScalarFamily.lean)
on the longer input interval.

Next [`turn_facts`](QtfPoint.lean) builds the lattice facts directly from
the separated words, smoothness and the retained estimates. It uses the
native labels obtained from quarter turns. This avoids requiring
field equations or sector scaling to get the rotations.
[`current_of_turns`](QtfRestore.lean) then uses the chosen models,
named currents, their dimensions, the supplied half multiplet, the
recovered frame and [`spin_of_quarter`](../reconstruction_leaves_20261230/Recon/Compose/QuarterRoot.lean#L48).
[Both interval proofs](QtfEnd.lean) use the resulting implication.
No converse for the change to quarter turns or scalar shift is claimed.

## Verification

The [verifier](frame.py) extends the [previous verifier](../overlap_free_jets_20261231/jets.py).
It retains its 4,443 checks and adds 166 declarations in 41 modules,
including 14 exact theorem types. Eight pinned upstream modules complete
the import graph. It checks the statement closure separately and replays
4,468 project modules with the Lean 4.19.0 kernel. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. These checks concern the
stated implications, including all their premises.

This independent check compares the flattened fields of the Lean
structures and checks the two components of `QuarterConditions`.
Run with the same imports as the verifier after building the objects.

~~~lean
import QtfEnd
open Lean Elab Command in
elab "#compare_inputs" : command => do
  let env ← getEnv
  let fields := fun n => (getStructureFieldsFlattened env n (includeSubobjectFields := false)).toList
  let family := fields ``Recon.ScalarEstimates
  unless family.length == 8 && family.contains `scalar do throwError "family {family}"
  let quarter := fields ``Recon.Quarter.QuarterConditions
  unless quarter == [`maps,`current] do throwError "quarter {quarter}"
  for (old, mid, new, k) in [(``LinearJets.JetInputs, ``FrameRotation.FixedInputs, ``FrameRotation.TurnInputs, 22),
      (``LinearJets.JetRegulated, ``FrameRotation.FixedRegulated, ``FrameRotation.TurnRegulated, 24),
      (``LinearJets.JetZeroMass, ``FrameRotation.FixedZeroMass, ``FrameRotation.TurnZeroMass, 23)] do
    let lhs := fields old
    let fixed := fields mid
    let rhs := fields new
    let a := lhs.map fun n => if n == `shortDistanceFrame then `fixedFrame else n
    let b := (a.erase `currentSpinHalf).map fun n => if n == `rotationsOnLabels then `latticeRotations else n
    unless lhs.length == k && fixed == a && rhs == b && rhs.length + 1 == k &&
        rhs.contains `sectorFreeLimit && rhs.contains `fixedFrame && rhs.contains `latticeRotations &&
        !rhs.contains `fieldEquations && !rhs.contains `freeLimitLevel do
      throwError "fields differ {old} {lhs} {mid} {fixed} {new} {rhs}"
    logInfo m!"PASS family={family.length} {old}={lhs.length} {mid}={fixed.length} {new}={rhs.length} quarter={quarter} {rhs}"

#compare_inputs
~~~

## Attribution

[The lattice DAG](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), its free model,
[the scalar shift](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2118) and
[quarter turns](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2133) are work of
Hope7Happiness and Claude Opus 5.6. The mean and unitary density come
from the existing GoT and Ward libraries. The present proof uses the
[sector argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2105),
[its verification update](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2108) and
[the free-jet bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2128).
Li Botao and OpenAI Codex GPT-6 independently obtained the mixture
reduction in [#2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2093) and the
[free-rank bound](../mass_gap_u18_normalized_sector_20261230/FreeRank.lean)
in [#2121](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2121), integrated through
[#2126](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2126). See also [#2144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2144)
for their integration into the native lists. The new results here are the
frame equivalence and its use together with both upstream refinements.
