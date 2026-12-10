import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace WardSecondReview130

/-- Algebra after the actual original full compact score has been defined.
The gauge force has both the temporal and spatial B sums. -/
theorem score_resolve (g b c ferm div E : ℝ)
    (hE : E = -2*g*(b+c)+ferm-div) :
    -g*b/2 = E/4+g*c/2-ferm/4+div/4 := by
  rw [hE]
  ring

/-- If u denotes the fixed spatial average of the electric plaquette
trace, the two temporal plaquettes contribute the SUM of its values,
not their difference. The remaining Haar coefficient is a true scalar
second-time difference. -/
theorem haar_sum_cancels (um u up : ℝ) :
    3*u/8 - (3/16)*((u+um)+(up+u))/2 =
       (3/8)*(u-(2*u+um+up)/4) := by
  ring

/-- Exact quadratic expansion for the cube increment Q+Bcal. -/
theorem cube_square (q b : ℝ) :
    -(q+b)^2/4 = -q^2/4-q*b/2-b^2/4 := by
  ring

/-- Odd projection of the difference of an arbitrary unreflected current
and its true site-reflected partner v; no pre-existing parity assumed. -/
theorem bond_even_before_difference (r u v : ℝ) (hr : r ≠ 0) :
    ((1-r⁻¹)*u-(1-r)*v)/2=(1-r⁻¹)*(u+r*v)/2 := by
  field_simp [hr]
  ring

/-- Actual bounded-h local pair price: the intrinsic DC factor
≤ C min(N,1/h), so the external temporal difference survives. -/
theorem local_weight (w h K N : ℝ) (hw : 0 ≤ w) (hh : 0 < h)
    (hK : 0 ≤ K) (hk : K*(w^2+h^2) ≤ w^2) :
    h^2*K*min N (1/h) ≤ w/2 := by
  have den : 0 < w^2+h^2 := by positivity
  have hpaid : (h*K)*(w^2+h^2) ≤ h*w^2 := by
    calc
      (h*K)*(w^2+h^2) = h*(K*(w^2+h^2)) := by ring
      _ ≤ h*w^2 := mul_le_mul_of_nonneg_left hk hh.le
  have hmax : h*w^2 ≤ (w/2)*(w^2+h^2) := by
    nlinarith [mul_nonneg hw (sq_nonneg (w-h))]
  have h3 : h*K ≤ w/2 := by
    by_contra! hc
    exact not_lt_of_ge (hpaid.trans hmax) (mul_lt_mul_of_pos_right hc den)
  calc
    h^2*K*min N (1/h) ≤ h^2*K*(1/h) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (sq_nonneg _) hK)
    _ = h*K := by field_simp [ne_of_gt hh]
    _ ≤ w/2 := h3

/-- High gap extra K factor, before multiplying the oscillator estimate. -/
theorem high_gap_weight (w h t K : ℝ) (ht : 0 < t)
    (hht : t ≤ h) (hK : 0 ≤ K) (hk : K*(w^2+h^2) ≤ w^2) :
    K ≤ w^2/t^2 := by
  have ht2 : 0 < t^2 := by positivity
  have hs : t^2 ≤ w^2+h^2 := by nlinarith [sq_nonneg w,hht]
  apply (le_div_iff₀ ht2).mpr
  exact (mul_le_mul_of_nonneg_left hs hK).trans hk

#print axioms score_resolve
#print axioms haar_sum_cancels
#print axioms cube_square
#print axioms bond_even_before_difference
#print axioms local_weight
#print axioms high_gap_weight
end WardSecondReview130
