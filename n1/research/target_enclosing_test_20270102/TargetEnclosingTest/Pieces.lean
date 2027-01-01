import TargetEnclosingTest.Margins

/-! Split an actual compact complex test. Pointwise and integrated absolute mass are unchanged. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory
variable {x : J → E4} {w : ℝ} (p : 0 < w) {f : Tst} (t : HasCompactSupport f)

def piece (x : J → E4) {w : ℝ} (p : 0 < w) {f : Tst} (t : HasCompactSupport f)
    (i : Fin (menu J)) : Tst :=
  (t.mul_left (f := fun y => (patch x p i y : ℂ))).toSchwartzMap <|
    (Complex.ofRealCLM.contDiff.comp (patch_smooth p i)).mul (f.smooth ⊤)

theorem piece_eval (i : Fin (menu J)) (y : E4) :
    piece x p t i y = (patch x p i y : ℂ) * f y := rfl

theorem piece_support (i : Fin (menu J)) :
    tsupport (piece x p t i) ⊆ tsupport f ∩ tsupport (patch x p i) := by
  apply Set.subset_inter
  · exact tsupport_mul_subset_right (f := fun y => (patch x p i y : ℂ)) (g := f)
  · exact (tsupport_mul_subset_left (f := fun y => (patch x p i y : ℂ)) (g := f)).trans
      (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _)

variable (b : ∀ y ∈ tsupport f, ∑ i, patch x p i y = 1)
include b in
theorem piece_add : ∑ i, piece x p t i = f := by
  ext y
  rw [sum_apply]
  simp only [piece_eval,← Finset.sum_mul,← Complex.ofReal_sum]
  by_cases e : f y = 0
  · rw [e,mul_zero]
  · rw [b y (subset_closure (show y ∈ Function.support f from e)),Complex.ofReal_one,one_mul]

include b in
theorem piece_value (y : E4) : ∑ i, ‖piece x p t i y‖ = ‖f y‖ := by
  simp only [piece_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg (patch_nonneg p _ _),
    ← Finset.sum_mul]
  by_cases e : f y = 0
  · rw [e,norm_zero,mul_zero]
  · rw [b y (subset_closure (show y ∈ Function.support f from e)),one_mul]

include b in
theorem piece_total : ∑ i, (∫ y, ‖piece x p t i y‖) = ∫ y, ‖f y‖ := by
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall (piece_value p t b))
  · exact fun i _ => (piece x p t i).integrable.norm

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.piece
#print axioms TargetEnclosingTest.piece_eval
#print axioms TargetEnclosingTest.piece_support
#print axioms TargetEnclosingTest.piece_add
#print axioms TargetEnclosingTest.piece_value
#print axioms TargetEnclosingTest.piece_total
