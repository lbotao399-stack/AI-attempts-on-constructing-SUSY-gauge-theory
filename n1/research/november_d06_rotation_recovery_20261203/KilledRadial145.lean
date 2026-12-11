import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace D06.R145KilledRadial

/-- The endpoint contribution in the radial Cauchy estimate is uniformly absorbable,
    with `s = sqrt k`. This is a scalar estimate, not the functional inequality. -/
theorem endpoint_absorb (s : ℝ) (hs : 1 ≤ s) :
    s^3 ≤ 8 * Real.exp (s^2 / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := s^2 / 2) (by positivity) 2
  norm_num [Nat.factorial] at h
  have hh : 0 ≤ (s-1)*s^3 := mul_nonneg (by linarith) (by positivity)
  nlinarith only [h, hh]

/-- Cost of moving from a sphere Haar inequality to the actual conditional
    weight bounded between positive multiples on the admissible support. -/
theorem conditional_ratio (E E₀ M M₀ lo hi C : ℝ) (hc : 0 ≤ C) (hlo : 0 ≤ lo)
    (hhi : 0 < hi) (he : lo * E₀ ≤ E) (hm : M ≤ hi * M₀) (hh : C * M₀ ≤ E₀) :
    (lo*C/hi)*M ≤ E := by
  calc
    (lo*C/hi)*M ≤ (lo*C/hi)*(hi*M₀) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = lo*(C*M₀) := by field_simp
    _ ≤ lo*E₀ := mul_le_mul_of_nonneg_left hh hlo
    _ ≤ E := he

/-- Algebraic root verification over a field; no floating-point cosines. -/
theorem reciprocal_notch {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    (1-(z+z⁻¹)*z+z^2) = 0 := by
  field_simp
  ring

#print axioms endpoint_absorb
#print axioms conditional_ratio
#print axioms reciprocal_notch
end D06.R145KilledRadial
