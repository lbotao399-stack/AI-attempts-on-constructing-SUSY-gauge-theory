import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace ToronResonanceAlgebra

noncomputable def c (B : ℝ) : ℝ := (1-1/B)/2
noncomputable def m (B : ℝ) : ℝ := -(2/(B-1))

theorem block_coefficient (B : ℝ) (hB : 1 < B) :
    B*c B = (B-1)/2 := by
  have hb : B ≠ 0 := by linarith
  unfold c
  field_simp [hb]

theorem resonance (B : ℝ) (hB : 1 < B) :
    m B + 1/(B*c B) = 0 := by
  rw [block_coefficient B hB]
  have h : B-1 ≠ 0 := by linarith
  unfold m
  field_simp [h]
  ring

theorem prior_denominator (b : ℝ) (hb : 1 < b) :
    1+b*c b*m (3*b) = 2*b/(3*b-1) := by
  rw [block_coefficient b hb]
  unfold m
  have h : 3*b-1 ≠ 0 := by linarith
  have h' : b*3-1 ≠ 0 := by linarith
  field_simp [h,h']
  ring

theorem prior_mean (b : ℝ) (hb : 1 < b) :
    b*m (3*b)/(1+b*c b*m (3*b)) = -1 := by
  rw [prior_denominator b hb]
  unfold m
  have h : 3*b-1 ≠ 0 := by linarith
  have h0 : b ≠ 0 := by linarith
  have h' : b*3-1 ≠ 0 := by linarith
  field_simp [h,h0,h']

theorem prior_no_resonance (b B : ℝ) (hb : 1 < b) (h : b < B) :
    0 < 1+b*c b*m B := by
  rw [block_coefficient b hb]
  unfold m
  have hd : 0 < B-1 := by linarith
  have he : 1+(b-1)/2*(-(2/(B-1))) = (B-b)/(B-1) := by
    field_simp [ne_of_gt hd]
    ring
  rw [he]
  exact div_pos (sub_pos.mpr h) hd

theorem ternary_gap (B : ℝ) (hB : 3 ≤ B) : -1 ≤ m B ∧ m B < 0 := by
  have hd : 0 < B-1 := by linarith
  unfold m
  constructor
  · have hh : 2/(B-1) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    linarith
  · exact neg_lt_zero.mpr (div_pos (by norm_num) hd)

theorem dispersion (m u v w z : ℝ) :
    (m+u+v+w+z)^2+(2*u-u^2)+(2*v-v^2)+(2*w-w^2)+(2*z-z^2)
      =m^2+2*(1+m)*(u+v+w+z)+2*(u*v+u*w+u*z+v*w+v*z+w*z) := by
  ring

theorem dispersion_gap (m u v w z : ℝ)
    (hm : -1 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    m^2 ≤ (m+u+v+w+z)^2+(2*u-u^2)+(2*v-v^2)+(2*w-w^2)+(2*z-z^2) := by
  rw [dispersion]
  have ha : 0 ≤ 1+m := by linarith
  have hsum : 0 ≤ 2*(1+m)*(u+v+w+z) := by positivity
  have hpair : 0 ≤ 2*(u*v+u*w+u*z+v*w+v*z+w*z) := by positivity
  linarith

theorem ternary_threshold_recurrence (b u : ℝ) :
    (3*b-1)*u/2 = 3*((b-1)*u/2)+u := by ring

theorem crossing_upper (t_prev t u : ℝ) (hprev : t_prev < 1)
    (ht : t = 3*t_prev+u) : t < 3+u := by linarith

theorem crossed_mean_large (t u : ℝ) (ht : 1 < t) (hupper : t < 3+u) :
    3 < (2*t+u)/(t-1) := by
  apply (lt_div_iff₀ (sub_pos.mpr ht)).2
  linarith

theorem threshold_mean_formula (B u t : ℝ) (hB : 1 < B)
    (ht : t = (B-1)*u/2) :
    B*(-u)/(1+B*c B*(-u)) = (2*t+u)/(t-1) := by
  have he : B*(-u) = -(2*t+u) := by rw [ht]; ring
  have hd : 1+B*c B*(-u) = -(t-1) := by
    rw [block_coefficient B hB, ht]
    ring
  rw [he,hd]
  exact neg_div_neg_eq _ _

#print axioms block_coefficient
#print axioms resonance
#print axioms prior_denominator
#print axioms prior_mean
#print axioms prior_no_resonance
#print axioms ternary_gap
#print axioms dispersion
#print axioms dispersion_gap
#print axioms ternary_threshold_recurrence
#print axioms crossing_upper
#print axioms crossed_mean_large
#print axioms threshold_mean_formula

end ToronResonanceAlgebra

namespace StressProductAlgebra

theorem robin_product (a b ap am bp bm : ℝ) :
    (ap*bp-am*bm)/2 =
      ((ap-am)/2)*b + a*((bp-bm)/2) +
      ((ap-a)*(bp-b)-(am-a)*(bm-b))/2 := by ring

-- The hypothesis is the exact periodic reindexing in the analytic proof.
theorem summation_by_parts {ι : Type*} (s : Finset ι)
    (e ep B Bm : ι → ℝ)
    (h : (∑ i ∈ s, e i * Bm i) = ∑ i ∈ s, ep i * B i) :
    (∑ i ∈ s, e i * (B i-Bm i)) =
          -(∑ i ∈ s, (ep i-e i)*B i) := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  linarith

theorem absorption (T B e E weight : ℝ) (h : E = - e * B) :
    e*T + weight*E = e*(T-weight*B) := by rw [h]; ring

#print axioms robin_product
#print axioms summation_by_parts
#print axioms absorption

end StressProductAlgebra
