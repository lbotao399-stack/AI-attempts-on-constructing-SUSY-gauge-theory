import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quadratic observable against the exact index penalty
-/

noncomputable section
namespace XuGap.WardDefect

theorem tail_constant (j : ℕ) (hj : 4 ≤ j) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    (j:ℝ)^2 * Real.sqrt (x^j) ≤ 16 * x^2 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _)]
    norm_num
  | succ j hj ih =>
    have h : 4 ≤ (j:ℝ) := by exact_mod_cast hj
    have ht : Real.sqrt x ≤ 1/2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,by nlinarith⟩
    have hb : ((j:ℝ)+1) ^ 2 * Real.sqrt x ≤ (j:ℝ)^2 :=
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans (by nlinarith)
    rw [Nat.cast_succ,pow_succ x,Real.sqrt_mul (pow_nonneg hx _),mul_comm (Real.sqrt (x^j)),
      ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ih

def chargedSquare (u : ℝ) : ℝ := u^2 * min 1 (max 0 (|u|-3))

theorem charged_continuous : Continuous chargedSquare :=
  (continuous_id.pow 2).mul
    (continuous_const.min (continuous_const.max (continuous_id.abs.sub continuous_const)))

theorem charged_nonnegative (u : ℝ) : 0 ≤ chargedSquare u :=
  mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_max_left _ _))

theorem charged_high (j : ℤ) (h : 4 ≤ j.natAbs) :
    chargedSquare j = (j:ℝ)^2 := by
  have hh : (4:ℝ) ≤ |(j:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h
  rw [chargedSquare,min_eq_left (le_trans (by linarith : (1:ℝ) ≤ |(j:ℝ)|-3)
    (le_max_right _ _)),mul_one]

theorem charged_low (j : ℤ) (h : j.natAbs ≤ 3) : chargedSquare j = 0 := by
  have hh : |(j:ℝ)| ≤ (3:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h
  rw [chargedSquare,max_eq_left (sub_nonpos.mpr hh),min_eq_right zero_le_one,mul_zero]

theorem charged_tail (j : ℤ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    chargedSquare j * Real.sqrt (x^j.natAbs) ≤ 16 * x^2 := by
  rcases le_or_gt 4 j.natAbs with h|h
  · rw [charged_high j h]
    have hh := tail_constant _ h hx hu
    rwa [Int.cast_natAbs,Int.cast_abs,sq_abs] at hh
  · rw [charged_low j (Nat.le_of_lt_succ h),zero_mul]
    positivity

#print axioms XuGap.WardDefect.tail_constant
#print axioms XuGap.WardDefect.chargedSquare
#print axioms XuGap.WardDefect.charged_continuous
#print axioms XuGap.WardDefect.charged_nonnegative
#print axioms XuGap.WardDefect.charged_high
#print axioms XuGap.WardDefect.charged_low
#print axioms XuGap.WardDefect.charged_tail

end XuGap.WardDefect
