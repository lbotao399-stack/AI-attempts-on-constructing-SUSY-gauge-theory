import ExteriorRead.Fibre
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single bounded multiplier on the two true heights, including both off-diagonal entries of the independent-row example. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {t w b r y γ : ℝ}

def height (t : ℝ) := t / Real.sqrt (1 + t^2)

def ratio (r c d : ℝ) := min 1 (|c-d| / r)

def spread (b r w : ℝ) := ratio r (height (b*w)) (height (2*(b*w)))

theorem height_bounds (ht : 0 ≤ t) (hs : t ≤ 1/2) :
    t/3 ≤ height (2*t) - height t := by
  have h₁ : height t ≤ t := div_le_self ht ((Real.one_le_sqrt).mpr
    (le_add_of_nonneg_right (sq_nonneg _)))
  have h₂ : 4*t/3 ≤ height (2*t) := by
    rw [height,le_div_iff₀ (by positivity)]
    have a : Real.sqrt (1+(2*t)^2) ≤ 3/2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      nlinarith
    linarith only [mul_le_mul_of_nonneg_left a ht]
  linarith

theorem spread_lower (hw : 0 < w) (hb : 0 < b) (hs : b*w ≤ 1/2)
    (hr : b*w ≤ r) : b*w/(3*r) ≤ spread b r w := by
  have hp := (mul_pos hb hw).trans_le hr
  rw [spread,ratio,le_min_iff]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  rw [abs_sub_comm]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    ((height_bounds (mul_pos hb hw).le hs).trans (le_abs_self _)) hp.le)
  refine le_of_eq ?_
  field_simp

def signal (w y u : ℝ) :=
  (1+(1+w)^2) * u * (ExteriorRead.weight w y * ExteriorRead.cell w y /
    ExteriorRead.partition w y)

theorem one_power (hw : 0 < w) (hw' : w ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ w) {u : ℝ} (hu : 0 ≤ u) :
    u/(2*w) ≤ signal w y u := by
  have h := (ExteriorRead.fixed_preweight hw hw' hy hy').2.2
  have a : 2 ≤ 1+(1+w)^2 := by nlinarith
  unfold signal
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right a hu)
    h (by positivity) (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem holder (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ w)
    (hb : 0 < b) (hs : b*w ≤ 1/2) (hr : b*w ≤ r) (hg : 0 ≤ γ) :
    (b*w/(3*r))^γ/(2*w) ≤ signal w y ((spread b r w)^γ) := by
  have hp := (mul_pos hb hw).trans_le hr
  have hh := spread_lower hw hb hs hr
  have ht : 0 ≤ spread b r w := le_trans (by positivity) hh
  exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hh hg)
    (by positivity)).trans (one_power hw hw' hy hy' (Real.rpow_nonneg ht _))

#print axioms Endpoint.height
#print axioms Endpoint.ratio
#print axioms Endpoint.spread
#print axioms Endpoint.height_bounds
#print axioms Endpoint.spread_lower
#print axioms Endpoint.signal
#print axioms Endpoint.one_power
#print axioms Endpoint.holder

end Endpoint
end
