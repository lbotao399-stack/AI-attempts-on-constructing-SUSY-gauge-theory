import XuGap.WardTaperExchange

/-!
# Two variational bounds allowing vanishing baseline densities
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {p q r M K : ℝ}

theorem log_floor (hp : 0 ≤ p) (hr : 0 ≤ r) (h : 0 < p → 0 < r) :
    p-r ≤ p*Real.log (p/r) := by
  rcases hp.eq_or_lt with h0|h0
  · rw [← h0,zero_mul]
    exact sub_nonpos.mpr hr
  have h1 := h h0
  have hl := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  rw [Real.log_div h1.ne' h0.ne'] at hl
  have hu := mul_le_mul_of_nonneg_left hl h0.le
  rw [mul_sub p (r/p), mul_div_cancel₀ _ h0.ne'] at hu
  rw [Real.log_div h0.ne' h1.ne']
  linarith

theorem log_ceiling (hp : 0 ≤ p) (h : 0 < p → 0 < r)
    (he : p ≤ Real.exp (M+K)*q) :
    p*Real.log (p/r) ≤ K*p + (M-1)*p + p*(q/r) := by
  rcases hp.eq_or_lt with h0|h0
  · simp [← h0]
  have h1 := h h0
  have hq : 0 < q := pos_of_mul_pos_right (h0.trans_le he) (Real.exp_pos _).le
  have hc := Real.log_le_log h0 he
  rw [Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp] at hc
  have hl := Real.log_le_sub_one_of_pos (div_pos hq h1)
  rw [Real.log_div hq.ne' h1.ne'] at hl
  rw [Real.log_div h0.ne' h1.ne']
  linarith only [mul_le_mul_of_nonneg_left hc h0.le,mul_le_mul_of_nonneg_left hl h0.le]

#print axioms XuGap.WardTaper.log_floor
#print axioms XuGap.WardTaper.log_ceiling

end XuGap.WardTaper
