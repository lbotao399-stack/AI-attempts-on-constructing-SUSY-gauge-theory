import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace D06R115HalfClock

theorem half_numerator (q c : ℝ) :
    (1-q*c)+(c-q) = (1-q)*(1+c) := by ring

theorem denominator_lower_left (q z : ℝ) (hq : 0 ≤ q) (hhalf : q ≤ 1/2)
    (hz : 0 ≤ z) : 1/4 ≤ (1-q)^2+q*z := by
  have hprod : 0 ≤ q*z := mul_nonneg hq hz
  have hs : 0 ≤ (1-q-1/2)*(1-q+1/2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem denominator_lower_right (q z c : ℝ) (hhalf : 1/2 ≤ q)
    (hc : 0 ≤ c) (hz : c ≤ z) : c/2 ≤ (1-q)^2+q*z := by
  have h1 : 0 ≤ q*(z-c) := mul_nonneg (by linarith) (sub_nonneg.mpr hz)
  have h2 : 0 ≤ (q-1/2)*c := mul_nonneg (sub_nonneg.mpr hhalf) hc
  nlinarith [sq_nonneg (1-q)]

theorem half_weight_numerator (q b bprev r co : ℝ) (hq : q ≤ 1)
    (hb : 0 ≤ b) (hbp : b ≤ 2*bprev) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hco : |co| ≤ 1) :
    |2*r*co*(1-q)*b| ≤ 4*(1-q)*bprev := by
  have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq
  have hbp0 : 0 ≤ bprev := by linarith
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg hr, abs_of_nonneg hq', abs_of_nonneg hb]
  calc
    2*r* |co| *(1-q)*b ≤ 2*r*1*(1-q)*b := by
      gcongr
    _ ≤ 2*1*1*(1-q)*b := by gcongr
    _ ≤ 2*1*1*(1-q)*(2*bprev) := by gcongr
    _ = _ := by ring

theorem half_hard_arc_bound (q b bprev r co d d0 : ℝ)
    (hq : q ≤ 1) (hb : 0 ≤ b) (hbp : b ≤ 2*bprev)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hco : |co| ≤ 1)
    (hd0 : 0 < d0) (hd : d0 ≤ d) :
    |(2*r*co*(1-q)*b)/d| ≤ (4/d0)*(1-q)*bprev := by
  have hdpos : 0 < d := lt_of_lt_of_le hd0 hd
  have hbp0 : 0 ≤ bprev := by linarith
  have hq0 : 0 ≤ 1-q := sub_nonneg.mpr hq
  rw [abs_div, abs_of_pos hdpos]
  calc
    _ ≤ (4*(1-q)*bprev)/d :=
      div_le_div_of_nonneg_right (half_weight_numerator q b bprev r co hq hb hbp hr hr1 hco) hdpos.le
    _ ≤ (4*(1-q)*bprev)/d0 :=
      div_le_div_of_nonneg_left (by positivity) hd0 hd
    _ = _ := by ring

theorem half_complex_numerator (q c s : ℝ) :
    ((1-q*c)+(c-q) = (1-q)*(1+c)) ∧
    ((-q*s)+s = (1-q)*s) := by constructor <;> ring

theorem pair_symmetrization (a b re im : ℝ) :
    ((a*re+b*re)+(b*re+a*re))/2 = (a+b)*re ∧
    ((a*im-b*im)+(b*im-a*im))/2 = 0 := by
  constructor <;> ring

theorem mixed_thermal_linear_nonnegative (li lj s : ℝ) (hi : 0 ≤ li) (hj : 0 ≤ lj)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (1-s)*li+s*lj := add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hi) (mul_nonneg hs hj)

theorem mixed_hessian_contact (f C pf qf pqf pC qC pqC : ℝ) :
  (pqf*C + qf*pC + pf*qC + f*pqC) - f*pqC =
  pqf*C + qf*pC + pf*qC := by ring

#print axioms half_numerator
#print axioms denominator_lower_left
#print axioms denominator_lower_right
#print axioms half_weight_numerator
#print axioms half_hard_arc_bound
#print axioms half_complex_numerator
#print axioms pair_symmetrization
#print axioms mixed_thermal_linear_nonnegative
#print axioms mixed_hessian_contact
end D06R115HalfClock
