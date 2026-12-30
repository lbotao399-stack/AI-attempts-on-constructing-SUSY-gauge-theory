import XuGap.WardTaperPairs

/-!
# Literal insertions in the positive and negative charge pairs
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n]

def deform (U : Config n) (a : Slot n → ℝ) :=
  perturbed charge (overlap U) (leftFactor (half n) (diag a)) (rightFactor (half n) (diag a)) 1

theorem deform_skew {U : Config n} {β : ℝ} (hu : gaugeDensity β U ≠ 0)
    {a : Slot n → ℝ} (ha : paired a) :
    (deform U a)ᵀ = -deform U a := by
  have hp : (half n)ᵀ * charge = charge * (1-half n) := by rw [half_transpose,half_charge]
  exact perturb_transpose _ _ _ _ charge_transpose (move_charge hu)
    (exchange _ _ _ hp (paired_diag ha) (half_diag a))
    (exchange_back _ _ _ hp (paired_diag ha) (half_diag a)) 1

omit [NeZero n] in
theorem diag_complement (a : Slot n → ℝ) : 1-diag a = rem a := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [rem,diag]
  · simp [rem,diag,h]

theorem deform_det (U : Config n) (a : Slot n → ℝ) :
    (deform U a).det = (charge (n := n)).det * (base (rem a) (1-overlap U)).det := by
  rw [deform,perturb_det,close_product _ _ half_square (half_diag a),one_smul,diag_complement]
  rfl

omit [NeZero n] in
theorem charge_norm : ‖(charge (n := n)).det‖ = 1 := by
  have h : ‖(charge (n := n)).det‖ ^ 2 = 1 := by
    rw [sq,← norm_mul,← Matrix.det_mul,charge_square,Matrix.det_neg]
    simp
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [norm_nonneg (charge (n := n)).det])

#print axioms XuGap.WardTaper.deform
#print axioms XuGap.WardTaper.deform_skew
#print axioms XuGap.WardTaper.diag_complement
#print axioms XuGap.WardTaper.deform_det
#print axioms XuGap.WardTaper.charge_norm

end XuGap.WardTaper
