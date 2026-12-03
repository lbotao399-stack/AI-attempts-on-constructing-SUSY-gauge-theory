import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

theorem mass_log_chart (x q qdot : ℝ) (hx : x ≠ 0) :
    q+x*qdot=x*(qdot+q/x) := by field_simp; ring

theorem paired_hs (u v : ℝ) : 2*u*v ≤ u^2+v^2 := by
  nlinarith [sq_nonneg (u-v)]

theorem dyadic_count_payment (C V s n : ℝ)
    (hV : 0 < V) (hs : 0 < s)
    (hn : n ≤ C*(1+V*s^2)) :
    n/(V*s^2) ≤ C/(V*s^2)+C := by
  have hp : 0 < V*s^2 := mul_pos hV (sq_pos_of_pos hs)
  apply (div_le_iff₀ hp).2
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hp)]
  linarith only [hn, show C * (1+V*s^2) = C+C*(V*s^2) by ring]

theorem density_variance_bound {ι : Type} (I : Finset ι)
    (mu nu X : ι → ℝ) (c t : ℝ)
    (hr : ∀ i ∈ I, nu i ≤ c*mu i) :
    (∑ i ∈ I, nu i*(X i-t)^2) ≤ c*(∑ i ∈ I, mu i*(X i-t)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

theorem engineering_a_two (a Q W : ℝ) (ha : a ≠ 0)
    (h : Q=a^4*W) : Q/a^4=W := by
  rw [h]; field_simp

#print axioms mass_log_chart
#print axioms paired_hs
#print axioms dyadic_count_payment
#print axioms density_variance_bound
#print axioms engineering_a_two
