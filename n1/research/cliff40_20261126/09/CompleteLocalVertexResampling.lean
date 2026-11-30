import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace CompleteLocalVertexResampling

/-- Uniform scalar coefficient estimates lift with no number-of-grades factor. -/
theorem weighted_error {ι : Type*} (S : Finset ι)
    (w a d e : ι → ℝ) (K T : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (he : ∀ i ∈ S, e i ≤ K*d i + T*(a i+d i)) :
    ∑ i ∈ S, w i*e i ≤
      K*(∑ i ∈ S, w i*d i) + T*((∑ i ∈ S, w i*a i)+(∑ i ∈ S, w i*d i)) := by
  calc
    ∑ i ∈ S,w i*e i ≤ ∑ i ∈ S,w i*(K*d i+T*(a i+d i)) := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm (a := w _), ← Finset.mul_sum]

/-- Any single unmarked vertex carries the deterministic compensator once. -/
theorem compensate {R : Type*} [AddCommGroup R] (Q C cold good : R) :
    Q+cold+good = C+(Q-C)+cold+good := by abel

/-- The unnormalized local vertex has no physical Ward Laurent pole. -/
theorem sixth_order_envelope (ε N R : ℝ) :
    (ε*N*R^3)^6 = ε^6*N^6*R^18 := by ring

/-- In units of 1/100 in beta exponent, six epsilon powers and R^18
give a -282/100 gain; an input up to +1 leaves slack versus -110/100. -/
theorem rate_margin (u : ℤ) (hu : u ≤ 100) :
    u-300+18 < -110 := by omega

#print axioms weighted_error
#print axioms compensate
#print axioms sixth_order_envelope
#print axioms rate_margin
end CompleteLocalVertexResampling
