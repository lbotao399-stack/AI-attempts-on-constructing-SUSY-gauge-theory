import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Contacts §4. Use one nonnegative majorant and leave its zeros in the sum.
A contact is squared against the majorant, not bounded by its supremum.
-/
namespace Overlap.Residual

variable {I : Type*} [Fintype I]

theorem signed_domination (z u v : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (pair : ∀ i, z i ^ 2 ≤ u i * v i) :
    (∑ i, z i)^2 ≤ (∑ i, u i)*(∑ i, v i) := by
  have upper : ∑ i, z i ≤ ∑ i, Real.sqrt (u i*v i) :=
    Finset.sum_le_sum fun i _ => Real.le_sqrt_of_sq_le (pair i)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hz i) upper 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun i _ => hu i) (fun i _ => hv i)
    (fun i _ => Real.sq_sqrt (mul_nonneg (hu i) (hv i)))

theorem incident_product (μ c w p L : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ p i) (hL : ∀ i, 0 ≤ L i)
    (pair : ∀ i, w i^2 ≤ p i*L i) :
    (∑ i, μ i*c i*w i)^2 ≤ (∑ i, μ i*c i^2*p i)*(∑ i, μ i*L i) := by
  refine signed_domination _ _ _
    (fun i => mul_nonneg (mul_nonneg (hμ i) (hc i)) (hw i))
    (fun i => mul_nonneg (mul_nonneg (hμ i) (sq_nonneg _)) (hp i))
    (fun i => mul_nonneg (hμ i) (hL i)) ?_
  intro i
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pair i) (sq_nonneg (μ i*c i))).trans_eq (by ring)

theorem incidence_at_zero {w p L : ℝ} (pair : w^2 ≤ p*L) (hp : p = 0) : w = 0 := by
  rw [hp, zero_mul] at pair
  exact sq_eq_zero_iff.mp (le_antisymm pair (sq_nonneg _))

/-- Pressure budget of Continuation (5), written as a recursion after division by volume. -/
theorem pressure_bound (D : ℕ → ℝ) (W x B : ℝ)
    (hx : 0 ≤ x) (hb : 0 ≤ B) (base : D 0 ≤ W)
    (step : ∀ j, D (j+1) ≤ x*(D j + B*(1-x))) :
    ∀ j, D j ≤ W*x^j + x*B := by
  intro j
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    exact base.trans (le_add_of_nonneg_right (mul_nonneg hx hb))
  | succ j ih =>
    refine (step j).trans ((mul_le_mul_of_nonneg_left
      (add_le_add_right ih (B*(1-x))) hx).trans_eq ?_)
    ring

#print axioms Overlap.Residual.signed_domination
#print axioms Overlap.Residual.incident_product
#print axioms Overlap.Residual.incidence_at_zero
#print axioms Overlap.Residual.pressure_bound

end Overlap.Residual
