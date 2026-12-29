import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Multiplier arithmetic, absorption, and the physical witness price.
The parameter p uses the elementary bounds 157/50 ≤ π ≤ 22/7.
-/
namespace Overlap.Rough

theorem green_reduce {x l m : ℝ} (hx : 0 < x) (hl : 0 < l)
    (hloss : x-l ≤ l*x/6) (hm : 1-m ≤ x/12) :
    1/l - m/x ≤ 1/4 := by
  rw [div_sub_div _ _ (ne_of_gt hl) (ne_of_gt hx)]
  apply (div_le_iff₀ (mul_pos hl hx)).mpr
  linarith [mul_le_mul_of_nonneg_left hm hl.le]

theorem green_extend {x l u k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h : x-l ≤ l*x/6) (h' : u-k ≤ k*u/6) :
    x+u-(l+k) ≤ (l+k)*(x+u)/6 := by
  linarith [mul_nonneg hx hk, mul_nonneg hu hl]

theorem cube_extend {m n x y : ℝ} (hn : n ≤ 1)
    (hx : 1-m ≤ x/12) (hy : 1-n ≤ y/12) (hm' : m ≤ 1) :
    1-m*n ≤ (x+y)/12 := by
  linarith [mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr hn)]

theorem absorption_factor {p v b : ℝ} (hp : 157/50 ≤ p)
    (hv : v ≤ 10) (hb : b ≤ 8/100) :
    Real.sqrt 6 / (8*p) * v + b/4 < 996/1000 := by
  have hs : Real.sqrt 6 ≤ 49/20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  have h0 : 0 < 8*p := by linarith
  have hm : Real.sqrt 6 / (8*p) * 10 < 976/1000 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h0]
    linarith
  linarith [mul_le_mul_of_nonneg_left hv (div_nonneg (Real.sqrt_nonneg 6) h0.le)]

theorem absorb_form {e d v : ℝ} (he : 0 ≤ e)
    (h : 961/1000*e ≤ 28*d + 961/1000*v)
    (h' : v ≤ 996/1000*e) : e ≤ 8000*d := by linarith

theorem no_pair {x y e f d g : ℝ}
    (h : x^2 + y^2 ≤ 8 * (27/4 : ℝ))
    (h1 : x^2 ≤ 4 * (27/4 : ℝ) → e ≤ 8000*d)
    (h2 : y^2 ≤ 4 * (27/4 : ℝ) → f ≤ 8000*g)
    (he : 8000*d < e) (hf : 8000*g < f) : False := by
  have hx : 4 * (27/4 : ℝ) < x^2 := lt_of_not_ge fun k => (not_le.mpr he) (h1 k)
  have hy : 4 * (27/4 : ℝ) < y^2 := lt_of_not_ge fun k => (not_le.mpr hf) (h2 k)
  linarith

theorem tilt_reserve {t r b : ℝ}
    (ht : 0 ≤ t) (hr : 64*t ≤ r) (hb : b ≤ 1/8) :
    (99/100 + 1/200) * (r^2/2) ≤ r^2/2 - b*t*r := by
  have hr0 : 0 ≤ r := by linarith
  linarith [mul_le_mul_of_nonneg_right hb (mul_nonneg ht hr0),
    mul_le_mul_of_nonneg_right hr hr0, sq_nonneg r]

theorem action_price {p : ℝ} (h : 157/50 ≤ p) (h' : p ≤ 22/7) :
    (2 + 1/64)*p^2 < 99/100*3*(168/25) ∧ (168:ℝ)/25 < 27/4 := by
  constructor
  · nlinarith [mul_self_le_mul_self (show 0 ≤ p by linarith) h']
  · norm_num

theorem collision_price {j loss : ℝ} (hj : 1 ≤ j) (hl : loss ≤ 1/128) :
    1/128 ≤ (2 + 1/64)*j - 2*j - loss := by linarith

theorem independent_site {m loss : ℝ} (hm : 0 ≤ m) (hl : loss ≤ 1/128) :
    1/128 ≤ (2 + 1/64)*(m+3) - 4 - m/2 - loss := by linarith

#print axioms Overlap.Rough.green_reduce
#print axioms Overlap.Rough.green_extend
#print axioms Overlap.Rough.cube_extend
#print axioms Overlap.Rough.absorption_factor
#print axioms Overlap.Rough.absorb_form
#print axioms Overlap.Rough.no_pair
#print axioms Overlap.Rough.tilt_reserve
#print axioms Overlap.Rough.action_price
#print axioms Overlap.Rough.collision_price
#print axioms Overlap.Rough.independent_site

end Overlap.Rough
