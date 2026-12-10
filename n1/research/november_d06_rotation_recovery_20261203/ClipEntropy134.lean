import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D06ClipEntropy134

/-- Differencing the actual imaginary-shift resolvent produces two
ordered resolvent factors, not a derivative of an ungapped inverse. -/
theorem shiftedDifference {K : Type*} [Field K] (x y z : K) (hx : x+z ≠ 0) (hy : y+z ≠ 0) :
    (x+z)⁻¹ - (y+z)⁻¹ = (y-x) * (x+z)⁻¹ * (y+z)⁻¹ := by
  field_simp
  ring

/-- On the actual good band the real resolvent plus the cubic-decaying
correction is the original inverse mark. -/
theorem goodBandCorrection (s u : ℝ) (hs : s ≠ 0) (hu : 0 < u) :
    s/(s^2+u^2) + u^2/(s*(s^2+u^2)) = 1/s := by
  have h : 0 < s^2+u^2 := by positivity
  field_simp

/-- The scalar objective of the entropy dual. Completing the square proves
an actual global optimizer on the positive half of the admissible cube. -/
theorem clippedQuadraticMax (x B c t : ℝ) (_hx : 0 ≤ x) (hB : 0 < B)
    (_hc : 0 ≤ c) (_ht0 : 0 ≤ t) (ht : t ≤ c) :
    t*x-B*t^2 ≤ (min (x/(2*B)) c)*x-B*(min (x/(2*B)) c)^2 := by
  by_cases h : x/(2*B) ≤ c
  · rw [min_eq_left h]
    have hh : 0 ≤ B*(t-x/(2*B))^2 := mul_nonneg (le_of_lt hB) (sq_nonneg _)
    have he : B*(x/(2*B))^2 = x^2/(4*B) := by field_simp; ring
    have he' : (x/(2*B))*x = x^2/(2*B) := by ring
    have hb : 2*B*(x/(2*B)) = x := by field_simp
    nlinarith [mul_assoc B 2 (x/(2*B)), hb, hh]
  · have H : c ≤ x/(2*B) := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right H]
    have hxc : 2*B*c ≤ x := by
      have hh := (le_div_iff₀ (show 0 < 2*B by positivity)).mp H
      nlinarith
    have hp : 0 ≤ (c-t)*(x - B*(c+t)) := by
      apply mul_nonneg (sub_nonneg.mpr ht)
      nlinarith [mul_nonneg (le_of_lt hB) (sub_nonneg.mpr ht)]
    nlinarith

/-- Small-response branch: exact quadratic price. -/
theorem smallEntropyBranch (x B c : ℝ) (hB : 0 < B)
    (h : x/(2*B) ≤ c) :
    (min (x/(2*B)) c)*x-B*(min (x/(2*B)) c)^2 = x^2/(4*B) := by
  rw [min_eq_left h]
  field_simp
  ring

/-- Saturated-amplitude branch, retaining the correct linear dual. -/
theorem largeEntropyBranch (x B c : ℝ) (hB : 0 < B) (hc : 0 ≤ c)
    (h : c ≤ x/(2*B)) : c*x/2 ≤ (min (x/(2*B)) c)*x-B*(min (x/(2*B)) c)^2 := by
  rw [min_eq_right h]
  have hh := (le_div_iff₀ (show 0 < 2*B by positivity)).mp h
  have hh' : 0 ≤ c*(x-2*B*c) := mul_nonneg hc (by nlinarith)
  nlinarith

/-- Finite one-coordinate minimum price underlying the sum in (7). -/
theorem dualTwoBranch (x B c : ℝ) (hB : 0 < B) (hc : 0 ≤ c) :
    min (x^2/(4*B)) (c*x/2) ≤ (min (x/(2*B)) c)*x-B*(min (x/(2*B)) c)^2 := by
  by_cases h : x/(2*B) ≤ c
  · rw [smallEntropyBranch x B c hB h]
    exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (largeEntropyBranch x B c hB hc (le_of_lt (lt_of_not_ge h)))

#print axioms shiftedDifference
#print axioms goodBandCorrection
#print axioms clippedQuadraticMax
#print axioms smallEntropyBranch
#print axioms largeEntropyBranch
#print axioms dualTwoBranch
end D06ClipEntropy134
