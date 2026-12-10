import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06R123CodeReview

-- Every D_I (at most two removed coordinates) lies in [1-c,1+c].
theorem posterior_pair_ratio (c a b d e : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1/4)
    (ha : |a-1| ≤ c) (hb : |b-1| ≤ c)
    (hd : |d-1| ≤ c) (he : |e-1| ≤ c) :
    |a*b/(d*e)-1| ≤ 8*c := by
  have hpos : 0 ≤ 1-c := by linarith
  have htop : 0 ≤ 1+c := by linarith
  have hr (x : ℝ) (h : |x-1| ≤ c) : 1-c ≤ x ∧ x ≤ 1+c := by
    have hh := abs_le.mp h
    constructor <;> linarith [hh.1,hh.2]
  have hprod (x y : ℝ) (hx : |x-1| ≤ c) (hy : |y-1| ≤ c) :
      (1-c)*(1-c) ≤ x*y ∧ x*y ≤ (1+c)*(1+c) := by
    obtain ⟨hx0,hx1⟩ := hr x hx
    obtain ⟨hy0,hy1⟩ := hr y hy
    exact ⟨mul_le_mul hx0 hy0 hpos (le_trans hpos hx0),
           mul_le_mul hx1 hy1 (le_trans hpos hy0) htop⟩
  have h1 := hprod a b ha hb
  have h2 := hprod d e hd he
  have den : 1/2 ≤ d*e := by nlinarith [h2.1,sq_nonneg c]
  have hp : 0 < d*e := by linarith
  have hbound : |a*b-d*e| ≤ 4*c := by
    apply abs_le.mpr
    constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]
  have hid : a*b/(d*e)-1 = (a*b-d*e)/(d*e) := by
    rw [sub_div, div_self (ne_of_gt hp)]
  rw [hid,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ 4*c := hbound
    _ ≤ 8*c*(d*e) := by nlinarith [mul_nonneg hc0 (show 0 ≤ d*e-1/2 by linarith)]

theorem cost_overflow (b n e : ℝ) (hbn : b ≤ n) (he : 0 ≤ e) :
    b*e ≤ n*e := mul_le_mul_of_nonneg_right hbn he

theorem correction_order : (3:ℚ)/16 < 1/2 ∧ 2*(3:ℚ)/16 < 1 := by norm_num

#print axioms posterior_pair_ratio
#print axioms cost_overflow
#print axioms correction_order
end D06R123CodeReview
