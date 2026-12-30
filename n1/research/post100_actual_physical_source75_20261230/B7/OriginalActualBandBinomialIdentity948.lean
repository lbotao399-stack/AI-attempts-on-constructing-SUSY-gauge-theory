import OriginalActualCompleteBandPath948
import Mathlib.RingTheory.PowerSeries.Binomial

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped BigOperators
namespace OriginalActualCompletePathMatrix948
noncomputable section

/-- The literal native Band recurrence is exactly the generalized
binomial coefficient of exponent −1/2, not a new fitted sequence. -/
theorem bandCoeff_eq_choose (k : ℕ) : bandCoeff k=Ring.choose (-1/2:ℂ) k := by
  induction k with
  | zero => simp [bandCoeff,Ring.choose_zero_right]
  | succ k ih =>
    rw [bandCoeff,ih]
    have hx := Ring.choose_smul_choose (-1/2:ℂ) (n:=k+1) (k:=k) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_succ] at hx
    have hz : (2*(k:ℂ)+2)≠0 := by
      have hpos : (0:ℝ)<2*(k:ℝ)+2 := by positivity
      exact_mod_cast hpos.ne'
    rw [← mul_div_assoc]
    apply (div_eq_iff hz).2
    linear_combination -2*hx

/-- Exact formal square-root identity used by the primary band source.
No actual physical spectral gap or analytic norm is assumed here. -/
def bandPS : PowerSeries ℂ := PowerSeries.mk bandCoeff

theorem bandPS_eq : bandPS = PowerSeries.binomialSeries ℂ (-1/2:ℂ) := by
  ext k
  simp [bandPS,bandCoeff_eq_choose]

theorem binomialPS_zero : PowerSeries.binomialSeries ℂ (0:ℂ) = 1 := by
  ext k
  cases k with
  | zero => simp [Ring.choose_zero_right]
  | succ k => simp [Ring.choose_zero_succ]

theorem binomialPS_one : PowerSeries.binomialSeries ℂ (1:ℂ) = 1+PowerSeries.X := by
  ext k
  rw [PowerSeries.binomialSeries_coeff,show (1:ℂ)=((1:ℕ):ℂ) by norm_num,Ring.choose_natCast]
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1<k+1+1),PowerSeries.coeff_X]

theorem bandPS_inverse_square : (1+PowerSeries.X)*bandPS*bandPS = 1 := by
  rw [← binomialPS_one,bandPS_eq,← PowerSeries.binomialSeries_add,
    ← PowerSeries.binomialSeries_add,show (1:ℂ)+(-1/2)+(-1/2)=0 by ring,binomialPS_zero]

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.bandCoeff_eq_choose
#print axioms OriginalActualCompletePathMatrix948.bandPS_eq
#print axioms OriginalActualCompletePathMatrix948.bandPS_inverse_square
