import VacuumRank.Vacuum

/-! Inverse weights must use +∞ at a singular matrix. This theorem
does not use division by zero in the real numbers. -/

open MeasureTheory
open scoped ENNReal
namespace VacuumRank

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Even a small atom at zero is fatal to an inverse moment.
The weight may vanish elsewhere. -/
theorem singular_moment {A : Set Ω} (hA : MeasurableSet A)
    (hμ : 0 < μ.real A) (M : Ω → ℝ≥0∞) (hM : ∀ x ∈ A, M x = ⊤) :
    ∫⁻ x, M x ∂μ = ⊤ := by
  have hn : μ A ≠ 0 := by
    intro he
    simp [measureReal_def, he] at hμ
  apply top_unique
  calc
    (⊤ : ℝ≥0∞) = ∫⁻ x, A.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator hA, setLIntegral_const, ENNReal.top_mul hn]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · simp [hx, hM x hx]
      · simp [hx]

theorem inverse_moment {A : Set Ω} (hA : MeasurableSet A) (hμ : 0 < μ.real A)
    (W F : Ω → ℝ≥0∞) (hW : ∀ x ∈ A, W x ≠ 0) (hF : ∀ x ∈ A, F x = 0) :
    ∫⁻ x, W x * (F x)⁻¹ ∂μ = ⊤ := by
  apply singular_moment hA hμ
  intro x hx
  rw [hF _ hx, ENNReal.inv_zero, ENNReal.mul_top (hW _ hx)]

end VacuumRank

#print axioms VacuumRank.singular_moment
#print axioms VacuumRank.inverse_moment
