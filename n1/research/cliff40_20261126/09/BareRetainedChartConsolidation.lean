import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace BareRetainedChartConsolidation

theorem head_split (a e δ : ℝ) (he : 0 ≤ e) (hδ : 0 ≤ δ) :
    a+δ/4+2*(e/2)+δ/4 ≤ a+2*e+δ := by linarith

theorem shape_price (p c : ℝ) (k m : ℕ) :
    (p*(1+c)^k)*(1+c)^m = p*(1+c)^(k+m) := by
  rw [pow_add, mul_assoc]

theorem shape_dominate (s c : ℝ) (hs : 0 ≤ s) (h : s ≤ c) (k : ℕ) :
    (1+s)^k ≤ (1+c)^k := by
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

theorem optional_tolerance (v δ θ : ℝ) (hv : 0 < v)
    (ht : 0 ≤ θ) (hθ : θ ≤ δ/(128*v)) :
    3*θ ≤ δ/(16*v) := by
  have hh := (le_div_iff₀ (show 0<128*v by positivity)).mp hθ
  apply (le_div_iff₀ (show 0<16*v by positivity)).mpr
  have hz : 0 ≤ θ*v := mul_nonneg ht hv.le
  nlinarith only [hh,hz]

theorem tree_margin (v δ θ : ℝ) (hv : 0 < v) (hδ : 0 < δ)
    (hθ : θ ≤ δ/(128*v)) :
    4*v*(4*θ)/δ ≤ (1:ℝ)/8 := by
  have hh := (le_div_iff₀ (show 0<128*v by positivity)).mp hθ
  apply (div_le_iff₀ hδ).mpr
  nlinarith

theorem second_margin (v δ C P θ : ℝ) (hv : 0 < v)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (ht : 0 ≤ θ)
    (hθ : θ ≤ δ/(256*v*(1+C*P))) :
    8*C*P*θ ≤ δ/(32*v) := by
  have hh := (le_div_iff₀ (show 0<256*v*(1+C*P) by positivity)).mp hθ
  have hz : 0 ≤ θ*v := mul_nonneg ht hv.le
  apply (le_div_iff₀ (show 0<32*v by positivity)).mpr
  nlinarith only [hh,hz]

theorem reference_recenter (a b : ℝ) :
    Real.exp a = Real.exp b * Real.exp (a-b) := by
  rw [←Real.exp_add]
  congr 1
  ring

#print axioms head_split
#print axioms shape_price
#print axioms shape_dominate
#print axioms optional_tolerance
#print axioms tree_margin
#print axioms second_margin
#print axioms reference_recenter
end BareRetainedChartConsolidation
