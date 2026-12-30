import TwistedVacuum.Positive

/-! Averaging positive factors over the cut without a dimension bound. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {A B : ι → ι → ℝ}
variable {X : Type} [MeasurableSpace X] {μ : Measure X}


theorem form_integral (K : X → ι → ι → ℝ) (h : ∀ i j, Integrable (fun x => K x i j) μ)
    (c : ι → ℝ) :
    form (fun i j => ∫ x, K x i j ∂μ) c = ∫ x, form (K x) c ∂μ := by
  unfold form
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum]
    · simp only [integral_const_mul]
    · exact fun j _ => (h i j).const_mul _
  · exact fun i _ => integrable_finset_sum _ fun j _ => (h i j).const_mul _

theorem multiplier_integral (K : X → ι → ι → ℝ)
    (h : ∀ i j, Integrable (fun x => K x i j) μ) (hK : ∀ x, Multiplier (K x)) :
    Multiplier (fun i j => ∫ x, K x i j ∂μ) := by
  intro C hc c
  have h' : ∀ i j, Integrable (fun x => K x i j * C i j) μ :=
    fun i j => (h i j).mul_const _
  have e := form_integral (fun x i j => K x i j * C i j) h' c
  simp only [integral_mul_const] at e
  rw [e]
  exact integral_nonneg fun x => hK x _ hc c

#print axioms TwistedVacuum.form_integral
#print axioms TwistedVacuum.multiplier_integral

end TwistedVacuum
end
