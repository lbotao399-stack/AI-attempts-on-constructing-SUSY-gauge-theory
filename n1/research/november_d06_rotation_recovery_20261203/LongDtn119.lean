import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Finite receipts for the actual R119 restricted two-analytic-leg supplier.
No analytical estimate or physical acceptance is axiomatised. -/
namespace D06R119Long

theorem rotCorrection (t x y z : ℝ) (sphere : t^2+x^2+y^2+z^2=1) :
  t^2+x^2-y^2-z^2-1 = -2*(y^2+z^2) ∧
  (2*(x*y-t*z) = 2*x*y-2*t*z) := by constructor <;> linarith

theorem pop_single (n h c : ℕ) (h0 : n ≤ h+2*c) :
    n+1 ≤ (h+1)+2*c := by omega

theorem pop_pair (n h c : ℕ) (h0 : n ≤ h+2*c) :
    n+2 ≤ h+2*(c+1) := by omega

theorem fact_sq (n : ℕ) : n.factorial*n.factorial ≤ (2*n).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (2*(n+1))=2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
    calc
      _ = (n+1)*(n+1)*(n.factorial*n.factorial) := by ring
      _ ≤ (2*n+1+1)*(2*n+1)*(2*n).factorial := by gcongr <;> omega
      _ = _ := by ring

theorem odd_fact_sq (n : ℕ) : n.factorial*n.factorial ≤ (2*n+1).factorial :=
  by
  rw [Nat.factorial_succ]
  exact (fact_sq n).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem corrected_subsum (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1+(a-1)+(b-1) ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem quadratic_min_cap (m d cap : ℝ) (hc : m ≤ cap) (hd : 0 ≤ d) : m*d ≤ cap*d :=
  mul_le_mul_of_nonneg_right hc hd

theorem half_abel_budget (l m β : ℝ) (hb : 0 < β)
    (hs : 0.27*l+3.9*m ≤ 0.60*β) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    3.35*(l*m)/β ≤ 0.48*(0.27*l+3.9*m) := by
  apply (div_le_iff₀ hb).mpr
  have a : 0 ≤ 0.27*l+3.9*m := by positivity
  have b := mul_nonneg a (sub_nonneg.mpr hs)
  nlinarith [sq_nonneg (0.27*l-3.9*m), mul_nonneg hl hm]

theorem double_retained_failure (l m ma mb δ β : ℝ)
  (hl : 4*m-6 ≤ l) (hm : ma+mb=m) (ha : δ*β ≤ ma) (hb : δ*β ≤ mb) :
    9.96*δ*β-1.62 ≤ 0.27*l+3.9*m := by linarith

theorem far_hard_rate : (3:ℝ) < 8*(0.95*0.43) := by norm_num

theorem sufficient_cap : (3:ℝ)/8 < 9.96*0.038 := by norm_num

#print axioms rotCorrection
#print axioms pop_single
#print axioms pop_pair
#print axioms fact_sq
#print axioms odd_fact_sq
#print axioms corrected_subsum
#print axioms quadratic_min_cap
#print axioms half_abel_budget
#print axioms double_retained_failure
#print axioms far_hard_rate
#print axioms sufficient_cap
end D06R119Long
