import XuGap.WardMassOrderObservations

/-!
# Cancellation of the full diagonal quadratic coefficient
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def fit (a b D w : ℝ) :=
  Real.exp (a+b*w-D) ≤ partition r w ∧ partition r w ≤ Real.exp (a+b*w+D)

theorem centered_fit (hs : small v h) {a b D : ℝ}
    (hc : fit r a b D v) (hl : fit r a b D (step v (-h))) (hu : fit r a b D (step v h)) :
    Real.exp (-(4*D)) ≤ curvature r v h ∧ curvature r v h ≤ Real.exp (4*D) := by
  have hz := part_pos r hs.1
  have hp := pair_pos r hs
  have hl' := end_pos r (small_neg hs)
  have hu' := end_pos r hs
  rw [curvature,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hl.2 hu.2 hu'.le (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le hc.1 2)
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold step
    ring
  · refine le_trans (pow_le_pow_left₀ hz.le hc.2 2) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul hl.1 hu.1 (Real.exp_pos _).le hl'.le) (Real.exp_pos _).le)
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold step
    ring

#print axioms XuGap.WardMassOrder.fit
#print axioms XuGap.WardMassOrder.centered_fit

end XuGap.WardMassOrder
