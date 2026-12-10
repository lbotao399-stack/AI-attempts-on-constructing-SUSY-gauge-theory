import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace WardMiddleReview130

/-- The true literal joint placement of disjoint raw anchors is
    not the product of relative h's. Only the same-side right words
    are assumed to commute in this identity. -/
theorem literal_collision {A : Type*} [Ring A] (ax bx ay by' : A)
    (hc : by' * bx = bx * by') :
    (ax * bx) * (ay * by') - ax * ay * by' * bx =
      ax * (bx * ay - ay * bx) * by' := by
  have hr : ax * ay * by' * bx = ax * ay * bx * by' := by
    simpa only [mul_assoc] using congrArg (fun t => ax * (ay * t)) hc
  rw [hr]
  noncomm_ring

/-- R is site reflection, and R u=r^{-b}u for an even u on a
    site (b=0) or on a forward bond (b=1). This is its exact
    odd-projected backward difference multiplier, factoring the
    extra temporal derivative before applying any norm. -/
theorem reflected_backward (r z f fr : ℝ) (hr : r ≠ 0) :
    ((1-r⁻¹)*f - (1-r)*fr*z)/2 =
      (1-r⁻¹)*(f+r*fr*z)/2 := by
  field_simp [hr]
  ring

/-- A full scalar second temporal difference is invariant under
    reflection, so survives the same factorization. -/
theorem laplacian_even (r : ℝ) :
    (r + r⁻¹ - 2)/4 = (r⁻¹+(r⁻¹)⁻¹-2)/4 := by
  rw [inv_inv]
  ring

/-- The lower hard pivot keeps a positive spectral estimate;
    no condition on individual contact coefficients is used. -/
theorem hard_pivot_fraction (s x t : ℝ) (hs : 0 ≤ s)
    (hx : 0 < x) (hxt : x ≤ t) :
    x/(s+x) ≤ t/(s+t) := by
  have ht : 0 < t := lt_of_lt_of_le hx hxt
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hxt)]

/-- Both hyperbolic weights come from the same positive ratio,
    not a guessed relativistic dispersion law. -/
theorem sinh_sq_from_ratio (r : ℝ) (hr : r ≠ 0) :
    ((r-r⁻¹)/2)^2 =
       ((r-1)^2/r)*(1+((r-1)^2/r)/4) := by
  field_simp [hr]
  ring

/-- Retain both Cauchy energy costs in a positive common reference;
    this is also the factor needed at arbitrarily small h. -/
theorem extra_time_weight (w h H K : ℝ) (hH : 0 ≤ h ∧ h ≤ H)
    (hK : 0 ≤ K) (hk : K*(w^2+h^2) ≤ w^2) :
    K*h^4 ≤ w^2*H^2 := by
  have h0 : K*h^2 ≤ w^2 := by nlinarith [mul_nonneg hK (sq_nonneg w)]
  have h1 : h^2 ≤ H^2 := by nlinarith [hH.1,hH.2]
  calc
    K*h^4=(K*h^2)*h^2 := by ring
    _ ≤ w^2*h^2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg h)
    _ ≤ w^2*H^2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg w)

#print axioms literal_collision
#print axioms reflected_backward
#print axioms laplacian_even
#print axioms hard_pivot_fraction
#print axioms sinh_sq_from_ratio
#print axioms extra_time_weight
end WardMiddleReview130
