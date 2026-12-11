import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06WeightedVerticalBand144
/-- Combining the supported pin inequality with the rough Caccioppoli bound
does not lose the larger bad-event factor nor its square. -/
theorem nestedAbsorption (s energy large b g k l : ℝ)
    (hb : 0 ≤ b) (hg : b*g ≤ 1/2) (hs : 0 ≤ s)
    (hpin : s ≤ b*energy + k*large)
    (hgrad : energy ≤ g*s + l*large) :
    s ≤ 2*(b*l+k)*large := by
  nlinarith [mul_le_mul_of_nonneg_left hgrad hb, mul_le_mul_of_nonneg_right hg hs]

/-- Abstract nested **operator-norm-squared** cutoffs. No conditional independence. -/
theorem nestedIteration (E : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (step : ∀ j, E j ≤ θ*E (j+1)) (start n : ℕ) :
    E start ≤ θ^n * E (start+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      E start ≤ θ^n * E (start+n) := ih
      _ ≤ θ^n * (θ * E (start+n+1)) :=
        mul_le_mul_of_nonneg_left (step _) (pow_nonneg hθ _)
      _ = θ^(n+1) * E (start+(n+1)) := by rw [pow_succ]; ring_nf

/-- Integer toy scale m=β², window count ∝β. -/
theorem multiplierScale (b : ℝ) (h : 1 ≤ b) :
    1/(b*b^2) + (b^2+b^2)/(b^2)^2 ≤ 3/b^2 := by
  have bp : 0 < b := by linarith
  field_simp
  nlinarith [sq_nonneg b, mul_nonneg (sub_nonneg.mpr h) (le_of_lt bp)]

/-- Lattice spectral tail threshold: k^-2+n²s²≤c gives off-bad v≥s². -/
theorem globalTinyThreshold (v s den c : ℝ) (hd : 0 < den)
    (h1 : c/den ≤ v) (h2 : s^2*den ≤ c) : s^2 ≤ v :=
  le_trans ((le_div_iff₀ hd).2 h2) h1

/-- Coarse low-wave density times far-small stationary tail.
In exponential bookkeeping B, G and L are the field exponent,
volume tail coefficient and log(1/s), respectively. -/
theorem coarseTailAbsorb (B G L vol : ℝ) (hv : 0 ≤ vol)
    (h : B ≤ G*L/2) : B*vol - G*vol*L ≤ -(G*vol*L/2) := by
  nlinarith [mul_le_mul_of_nonneg_right h hv]

/-- First terminal contribution of the layer cake; true infinite inverse
integrability additionally requires the all-s estimate. -/
theorem dyadicIntegralGuard (p exponent : ℝ) (hp : 0 ≤ p) (hg : 2*p+1 ≤ exponent) :
    0 < exponent-p ∧ p/(exponent-p) ≤ 1 := by
  have h : 0 < exponent-p := by linarith
  exact ⟨h, (div_le_one h).2 (by linarith)⟩

/-- Physical powers after passing from the divergence to the full vertical norm. -/
theorem twoCalendars : (1:ℚ)/2/2 = 1/4 ∧ (1:ℚ)/2 = 1/2 := by norm_num

#print axioms nestedAbsorption
#print axioms nestedIteration
#print axioms multiplierScale
#print axioms globalTinyThreshold
#print axioms coarseTailAbsorb
#print axioms dyadicIntegralGuard
#print axioms twoCalendars
end D06WeightedVerticalBand144
