import LatticeDag.Split.Ring.Expansion
import LatticeDag.Split.Ring.Neutral
import LatticeDag.Split.Ring.Rotation

/-!
# The exact scalars, and all ring leaves together

* `ScalarStep` (routine leaf, not proved): the finite algebra of [OA Chiral ring relation §5].
* `ringLeaves` (proved): the five present leaves from the new ones.
-/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring

namespace LatticeDag.RingSplit

variable {M : Free} {P : Programme} {E : Euclid P} {n : Names}

/-- **Leaf, routine.** If a theory has a frame, its closed scalars of dimension at most six are multiples of `φ`
plus variations. Paper proof, after [OA `overlap_chiral_ring_relation_dec27.md`, lines 332-393, Lemmas 5, 6, Steps 1-3], without the charge: a sector is a left spin and a right weight.
`im q⁰ ⊂ 𝓑_∞ ⊂ 𝓩_∞ ⊂ im q⁰ ⊕ ℂS ⊕ ℂS²`, because a letter of the cohomology without right weight is a `λ`. Steps 1 and 2 give `S² ∈ 𝓑_∞`. The limits of `φ` are
multiples of `S`, because the frame is one map for all dimensions (`Frame.step`) and `S` is the only closed scalar of dimension three. If `φ` is a variation, then `S ∈ 𝓑_∞` and `𝓩 = 𝓑`; if not, `dim 𝓩 ≤ dim 𝓑 + 1` and `𝓩 = 𝓑 ⊕ ℂφ`.
Needs: the table of [lines 316-324] and Lemma 6 for the concrete `M` (finite computation), projections to a spin that pass to the limit, dimensions of limits
of subspaces. It is false for a wrong `M`, as `FreeFacts`. -/
def ScalarStep (M : Free) : Prop := ∀ T : Theory, LabelSpaces T → LabelRotations T → LabelCharges T → LabelRules T → Multiplet T → Anomaly T → CurlExact T →
  (∀ B ∈ T.dim 8, T.LeftScalar 4 B → B ≠ 0 → T.δb 0 B ≠ 0) → (∃ F : Frame M T, F.Free3 ∧ F.Sizes ∧ F.Shell) →
  ∀ V ∈ T.dim 12, (∀ g, T.rot g V = V) → T.δb 0 V = 0 → ∃ a : ℂ, ∃ Y ∈ T.dim 11, T.LeftScalar 1 Y ∧ V = a • T.φ + T.δb 0 Y

theorem scalarExact (core : ShortDistanceFrame M P) (step : ScalarStep M) (square : SquareNotClosed P) (hF : P.FieldOperators) (hL : P.LorentzRestored)
    (hQ : P.Supercharges) (hM : P.CurrentMultiplet) (hA : P.AnomalyNonzero) (la : LabelAlgebra P) : ScalarExact P := fun s e inj cu =>
  step _ (hF s).1 (hL s e).1 (hQ s e).1 (la s e) (hM s e) (hA s e) cu (square s e inj (la s e) (hM s e) (hA s e)) (core s e (hL s e).1)

/-- **The five present ring leaves from the new leaves.** -/
theorem ringLeaves (core : ShortDistanceFrame M P) (f : FreeFacts M) (step : ScalarStep M) (square : SquareNotClosed P) {X : Xi.Auxiliary P} (charge : LatticeCharge X E n) (zero : Xi.MassZero X)
    (expand : ExpansionBound P) (reg : RegularKernel)
    (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (named : Named P n) (ward : EuclideanWard P)
    (hF : P.FieldOperators) (hL : P.LorentzRestored) (hQ : P.Supercharges) (hM : P.CurrentMultiplet) (hA : P.AnomalyNonzero) (la : LabelAlgebra P) : RingLeaves P where
  spins := spinTable core f hL
  square := square
  infinitesimal := infinitesimalExact core f square hF hL hQ hM hA la
  euclidean := euclideanExpansion l c chosen words reg expand
  exact := neutralExact l c chosen words named ward charge zero (scalarExact core step square hF hL hQ hM hA la)

end LatticeDag.RingSplit
