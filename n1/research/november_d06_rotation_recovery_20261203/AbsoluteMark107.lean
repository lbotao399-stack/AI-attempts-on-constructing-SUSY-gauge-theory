import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite budget arithmetic for the nested two-grid argument;
    no reflection-positive path integral is assumed or formalized here. -/
namespace D06.AbsoluteMark107

theorem combining_log_bounds (x V c C k : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hx : x ≤ -c * V) (hy : x ≤ C * V - k) :
    x ≤ -c * V / 2 - (c/(2*(C+c))) * k := by
  have hd : 0 < 2*(C+c) := by linarith
  have w0 : 0 ≤ c / (2*(C+c)) := div_nonneg (le_of_lt hc) hd.le
  have w1 : c / (2*(C+c)) ≤ 1 := (div_le_one hd).2 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr w1)
  have h2 := mul_le_mul_of_nonneg_left hy w0
  have h : x ≤ (1-c/(2*(C+c)))*(-c*V) + c/(2*(C+c))*(C*V-k) := by
    calc
      x = (1-c/(2*(C+c)))*x + c/(2*(C+c))*x := by ring
      _ ≤ _ := add_le_add h1 h2
  calc
    x ≤ _ := h
    _ = _ := by field_simp; ring

theorem microface_root_cost (C v : ℝ) (hv : 128*C ≤ v) :
    16*C-v/4 ≤ -v/8 := by linarith

theorem offset_selection (raw selected retained : ℝ)
    (hr : raw ≤ 64*retained) (hs : retained ≤ 96*selected) :
    raw ≤ 6144*selected := by linarith

theorem lift_entropy (q : ℝ) (hq : 0 ≤ q) (M : ℕ) :
    (1 + 2*q)^M ≤ Real.exp (M*(2*q)) := by
  have hp : 1 + 2*q ≤ Real.exp (2*q) := by linarith [Real.add_one_le_exp (2*q)]
  calc
    (1+2*q)^M ≤ (Real.exp (2*q))^M := pow_le_pow_left₀ (by linarith) hp _
    _ = Real.exp (M*(2*q)) := (Real.exp_nat_mul (2*q) M).symm

#print axioms combining_log_bounds
#print axioms microface_root_cost
#print axioms offset_selection
#print axioms lift_entropy
end D06.AbsoluteMark107
