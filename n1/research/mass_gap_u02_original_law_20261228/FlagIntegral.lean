import XuGap.FiniteFlags

/-!
# Finite decisions partition the integral and its absolute mass
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {X : Type*} [MeasurableSpace X] (F : FlagRule X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {f : X → E}

theorem flagWeight_integrable (j : ℕ) (b : Fin j → Bool) (h : Integrable f μ) :
    Integrable (fun x => flagWeight F j b x • f x) μ := by
  refine h.mono ((flagWeight_measurable F j b).aestronglyMeasurable.smul
    h.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro x
  obtain ⟨h0,h1⟩ := flagWeight_bounds F j b x
  rw [norm_smul,Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem flagWeight_integral (j : ℕ) (h : Integrable f μ) :
    (∑ b : Fin j → Bool, ∫ x, flagWeight F j b x • f x ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_finset_sum _ (fun b _ => flagWeight_integrable F j b h)]
  simp only [← Finset.sum_smul,flagWeight_total,one_smul]

theorem flagWeight_mass (j : ℕ) (h : Integrable f μ) :
    (∑ b : Fin j → Bool, ∫ x, ‖flagWeight F j b x • f x‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
  have he (b : Fin j → Bool) (x : X) :
      ‖flagWeight F j b x • f x‖ = flagWeight F j b x • ‖f x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (flagWeight_bounds F j b x).1,smul_eq_mul]
  simp_rw [he]
  exact flagWeight_integral F j h.norm

theorem flagWeight_probability [IsProbabilityMeasure μ] (j : ℕ) :
    (∑ b : Fin j → Bool, ∫ x, flagWeight F j b x ∂μ) = 1 := by
  simpa using flagWeight_integral F j (integrable_const (μ := μ) (1 : ℝ))

end XuGap

#print axioms XuGap.flagWeight_integrable
#print axioms XuGap.flagWeight_integral
#print axioms XuGap.flagWeight_mass
#print axioms XuGap.flagWeight_probability
