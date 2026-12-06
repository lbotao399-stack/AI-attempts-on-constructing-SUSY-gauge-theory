import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
theorem static_pair_weight (r z : ℝ) (hr : r ≠ 0) (hr1 : 1-r ≠ 0) :
 ((1-r)^2/r)*(z*(1+r)/(1-r)) = z*(1+r)*(1-r)/r := by
 field_simp
theorem sixth_difference (d : ℝ) :
 (d+1)^6+(d-1)^6-2*d^6=30*d^4+30*d^2+2 := by ring
theorem sixth_difference_endpoint :
 (4:ℕ)^6-2*3^6=2638 ∧ (3:ℕ)^6=729 := by decide
theorem clock_difference (u v w : ℝ) (h : u*v=w^2) :
 (u-v)^2=u^2+v^2-2*w^2 := by
 nlinarith only [h]
theorem midpoint_subtraction {ι : Type} (I : Finset ι) (c g : ι → ℝ)
 (m : ℝ) (h : ∑ i ∈ I, c i=0) :
 (∑ i ∈ I, c i*g i) = ∑ i ∈ I, c i*(g i-m) := by
 simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]
theorem early_window_bound {ι : Type} (I : Finset ι) (c g : ι → ℝ) (T : ℝ)
 (hc : ∀ i ∈ I, c i ≤ T^4)
 (hg : ∀ i ∈ I, 0 ≤ g i) :
 (∑ i ∈ I, c i*g i) ≤ T^4*(∑ i ∈ I, g i) := by
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hg i hi)
#print axioms static_pair_weight
#print axioms sixth_difference
#print axioms sixth_difference_endpoint
#print axioms clock_difference
#print axioms midpoint_subtraction
#print axioms early_window_bound
