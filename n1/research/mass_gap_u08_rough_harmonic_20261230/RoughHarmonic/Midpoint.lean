import Source
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Symmetric control from a lower curvature bound

The path variable runs from -1 to 1. A different physical radius
enters by reparametrisation. The slope at zero can be arbitrary.
-/
open Set
namespace RoughHarmonic

theorem midpoint_lower (f f' f'' : ℝ → ℝ)
    (h₁ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (h₂ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, -2 ≤ f'' t) :
    2 * f 0 - 2 ≤ f (-1) + f 1 := by
  let g := fun t => f t + t*t
  have hg (t) (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt g (f' t + (t+t)) t := by
    simpa only [one_mul, mul_one, g] using
      (h₁ t ht).add ((hasDerivAt_id' t).mul (hasDerivAt_id' t))
  have hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun t => f' t + (t+t)) (f'' := fun t => f'' t + (1+1))
      (convex_Icc _ _) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_ ?_
    · intro t ht
      exact ((h₂ t (interior_subset ht)).add
        ((hasDerivAt_id' t).add (hasDerivAt_id' t))).hasDerivWithinAt
    · intro t ht
      change 0 ≤ f'' t + (1+1)
      linarith only [hb t (interior_subset ht)]
  have hc := hconv.2 (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    (right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num [smul_eq_mul, g] at hc
  linarith

theorem log_pair (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hl : 2 * Real.log w - 2 ≤ Real.log u + Real.log v) :
    2 * (Real.exp (-1) * w) ≤ u + v := by
  have hp : (Real.exp (-1) * w)^2 ≤ u*v := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hw.ne',
      Real.log_exp, Real.log_mul hu.ne' hv.ne']
    norm_num
    linarith only [hl]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hp, sq_nonneg (u-v)]

/-- An actual positive density along one segment. -/
theorem density_pair (w f' f'' : ℝ → ℝ)
    (hw : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < w t)
    (h₁ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun x => Real.log (w x)) (f' t) t)
    (h₂ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, -2 ≤ f'' t) :
    2 * (Real.exp (-1) * w 0) ≤ w (-1) + w 1 := by
  have h := midpoint_lower _ _ _ h₁ h₂ hb
  exact log_pair _ _ _ (hw _ (by norm_num)) (hw _ (by norm_num)) (hw _ (by norm_num)) h

end RoughHarmonic

#print axioms RoughHarmonic.midpoint_lower
#print axioms RoughHarmonic.log_pair
#print axioms RoughHarmonic.density_pair
