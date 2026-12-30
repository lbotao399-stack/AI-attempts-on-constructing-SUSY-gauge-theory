import PairedWords.Diagonal

/-! Quadratic form error for any coefficient vector, with no dependence on the number of fields beyond the explicit sum. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I]

def price (c : I → ℂ) : ℝ := (∑ i, ‖c i‖) ^ 2

theorem price_nonneg (c : I → ℂ) : 0 ≤ price c := sq_nonneg _

theorem form_cost {M T : I → I → ℂ} {r : ℝ} (c : I → ℂ)
    (h : ∀ i j, ‖M i j - T i j‖ ≤ r) :
    ‖quadratic c M - quadratic c T‖ ≤ price c * r := by
  simp only [quadratic,← Finset.sum_sub_distrib,← mul_sub]
  rw [price,pow_two,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

def CloseForm (M : I → I → ℂ) (c : I → ℂ) (η : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ‖quadratic c M - t‖ ≤ η

theorem near_gram {M T : I → I → ℂ} {r : ℝ} (c : I → ℂ)
    (h : ∀ i j, ‖M i j - T i j‖ ≤ r) (ht : Gram T) :
    CloseForm M c (price c * r) := by
  obtain ⟨t,b,e⟩ := ht c
  exact ⟨t,b,e ▸ form_cost c h⟩

#print axioms PairedWords.price
#print axioms PairedWords.price_nonneg
#print axioms PairedWords.form_cost
#print axioms PairedWords.CloseForm
#print axioms PairedWords.near_gram

end PairedWords
end
