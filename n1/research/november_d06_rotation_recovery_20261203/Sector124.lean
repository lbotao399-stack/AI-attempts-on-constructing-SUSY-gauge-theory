import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Component algebra for the R124 two-pivot signed Hermitian completion.
   r,s refer to the two smallest absolute character expectations. x,y
   refer to other cells. h is the actual remaining product (possibly zero);
   no lower bound for any nonzero expectation. Real identities apply to
   sesquilinear profiles by linearity on components. -/
namespace D06R124Sector

theorem abs_ratio_le_one (a b : ℝ) (h : |a| ≤ |b|) : |a / b| ≤ 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [abs_div, div_le_one (abs_pos.mpr hb)]
    exact h

theorem small_of_zero (r s : ℝ) (h : |r| ≤ |s|) (hs : s = 0) : r = 0 := by
  apply abs_eq_zero.mp
  exact le_antisymm (by simpa [hs] using h) (abs_nonneg _)

-- Pair (u,j), j not a pivot. In Lean division by zero is zero.
theorem u_other (s x h : ℝ) (hsx : |s| ≤ |x|) :
    (x*h)*(s/x)=s*h := by
  by_cases hx : x=0
  · simp [hx, small_of_zero _ _ hsx hx]
  · field_simp

-- Pair (v,j); if s vanishes so must r.
theorem v_other (r s x h : ℝ) (hrs : |r| ≤ |s|) (hsx : |s| ≤ |x|) :
    ((x*h)*(r/s))*(s/x)=r*h := by
  by_cases hs : s=0
  · simp [hs, small_of_zero _ _ hrs hs]
  · have hx : x ≠ 0 := fun q => hs (small_of_zero _ _ hsx q)
    field_simp

-- Pair (i,j), neither pivot. Both zero and multiple-zero arrays are included.
theorem other_other (r s x y h : ℝ)
    (hsx : |s| ≤ |x|) (hsy : |s| ≤ |y|) :
    (((x*y*h)*(r/s))*(s/x))*(s/y)=r*s*h := by
  by_cases hs : s=0
  · simp [hs]
  · have hx : x ≠ 0 := fun q => hs (small_of_zero _ _ hsx q)
    have hy : y ≠ 0 := fun q => hs (small_of_zero _ _ hsy q)
    field_simp

theorem k_contraction (d r s : ℝ) (h : |d| ≤ 1) (hrs : |r| ≤ |s|) :
    |d * (r/s)| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul h (abs_ratio_le_one _ _ hrs) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

theorem half_weights (k : ℝ) (h : |k| ≤ 1) :
    0 ≤ (1+k)/2 ∧ (1+k)/2 ≤ 1 ∧ 0 ≤ (1-k)/2 ∧ (1-k)/2 ≤ 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- Applies directly to i and conjugated j since all coefficients are real.
theorem signed_completion (k d x y b c : ℝ) :
    (((1+k)/2)*x+d*b)*(((1+k)/2)*y+d*c) -
      (((1-k)/2)*x-d*b)*(((1-k)/2)*y-d*c) =
      k*x*y+d*(b*y+x*c) := by ring

theorem reference_covariance (k d t b su sv : ℝ) (hu : su^2=1) :
    ((1+k)/2)*(sv*t) + (su*sv*d)*(su*b) =
      sv*(((1+k)/2)*t+d*b) := by
  linear_combination (sv*d*b)*hu

#print axioms abs_ratio_le_one
#print axioms small_of_zero
#print axioms u_other
#print axioms v_other
#print axioms other_other
#print axioms k_contraction
#print axioms half_weights
#print axioms signed_completion
#print axioms reference_covariance
end D06R124Sector
