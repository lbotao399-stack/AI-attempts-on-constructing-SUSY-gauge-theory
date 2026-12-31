import SeaDisk.Jets
import SeaDisk.AverageCoefficients

/-! Polynomial differentiation commutes exactly with the coefficient integral. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ[X]}

theorem euler_sum (h : P.natDegree ≤ d) (z : ℂ) :
    z * (derivative P).eval z = ∑ j ∈ Finset.range (d+1), P.coeff j * (j:ℂ) * z^j := by
  have v : (X*derivative P).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [euler_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),zero_mul]
  have a := eval_eq_sum_range' (Nat.lt_succ_of_le v) z
  simpa only [eval_mul,eval_X,euler_coeff] using a

theorem euler_integral (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ) (z : ℂ) :
    z * (derivative (averaged d μ f)).eval z =
      ∫ U, z * (derivative (f U)).eval z ∂μ := by
  rw [euler_sum (averaged_degree _ _ _)]
  simp_rw [euler_sum (h _) z]
  rw [integral_finset_sum _
    (fun j _ => ((coefficient_integrable h e j).mul_const _).mul_const _)]
  simp only [integral_mul_const,coefficient_integral h e]

#print axioms SeaDisk.euler_sum
#print axioms SeaDisk.euler_integral

end SeaDisk
end
