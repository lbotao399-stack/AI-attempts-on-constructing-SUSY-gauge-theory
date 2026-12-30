import SparseClient

/-! The sign of a simple charged zero determined by a complementary gap.
The reference vector lies in the negative grading subspace. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem opposite_grading (W : WilsonFrame I) (u w : I → ℂ)
    (hu : W.chir *ᵥ u = -u) (hw : W.chir *ᵥ w = w) : star u ⬝ᵥ w = 0 := by
  have e : -(star u ⬝ᵥ w) = star u ⬝ᵥ w := by
    calc
      _ = star (W.chir *ᵥ u) ⬝ᵥ w := by rw [hu,star_neg,neg_dotProduct]
      _ = _ := by
        rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,← Matrix.star_eq_conjTranspose,
          W.chirSA.star_eq,hw]
  linear_combination -e / 2

theorem gap_no_plus (W : WilsonFrame I) (t : ℝ) (ht : 0 < t) (u : I → ℂ)
    (hu : W.chir *ᵥ u = -u)
    (gap : ∀ w : I → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w) :
    Module.finrank ℂ (signedSubspace W.overlap W.chir 1) = 0 := by
  have h : signedSubspace W.overlap W.chir 1 = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨zero,plus⟩ := (signed_member _ _ _ _).mp hw
    rw [one_smul] at plus
    change w = 0
    apply mode_separation (ovEnergy W) u t 0 gap ht w _ (opposite_grading W u w hu plus)
    rw [ovEnergy,← Matrix.mulVec_mulVec,zero,Matrix.mulVec_zero,Complex.ofReal_zero,zero_smul]
  rw [h,finrank_bot]

variable {N : Side}

theorem negative_charged_index (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (e : Order N) (u : LineSite N → ℂ) (count : chargedCount N l α = 1)
    (hu : (firstLine N l α).chir *ᵥ u = -u)
    (gap : ∀ w : LineSite N → ℂ, star u ⬝ᵥ w = 0 →
      (1/20000:ℝ) * (star w ⬝ᵥ w).re ≤ tested (ovEnergy (firstLine N l α)) w) :
    chargedIndex N l α = -1 := by
  have plus : lineChiralDim (N:=N) (angle l α) (0,0) 1 = 0 :=
    gap_no_plus (firstLine N l α) (1/20000) (by norm_num) u hu gap
  rw [chargedCount,charged_split _ (magnetic_cap N l α hn) e,plus,zero_add] at count
  rw [chargedIndex,lineIndex,plus,count]
  norm_num

#print axioms opposite_grading
#print axioms gap_no_plus
#print axioms negative_charged_index
end Actual1655.EvenFlux
