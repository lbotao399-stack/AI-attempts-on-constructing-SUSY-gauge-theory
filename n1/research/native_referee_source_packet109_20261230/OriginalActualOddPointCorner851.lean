import Mathlib

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace OriginalActualOddPointCorner851

variable {H X T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] (μ : Measure X) (D : Submodule ℂ H)

/-- The exact actual typed hOdd receiver: one literal nonzero compact odd
smear on the selected smooth domain implies a nonzero projected point
corner of its own registered field. If all corners vanish, the original
two-band PointForm and exact sample identity force the same field to
vanish; no independent higher-mode test or choice of new field. -/
theorem pointCornerOfCompactNonzero
    (P : ℕ → H →L[ℂ] H) (B : X → ℕ → ℕ → H →L[ℂ] H)
    (point : X → D → D → ℂ)
    (smear : T → D →ₗ[ℂ] D) (profile : T → X → ℂ) (compact : T → Prop)
    (hAdj : ∀ j u v, ⟪P j u, v⟫_ℂ = ⟪u, P j v⟫_ℂ)
    (hForm : ∀ x u v, point x u v =
      ∑' j, ∑' k, ⟪P j (u : H), B x j k (P k (v : H))⟫_ℂ)
    (hSample : ∀ f, compact f → ∀ u v : D,
      ⟪(u : H), (smear f v : H)⟫_ℂ =
        ∫ x, profile f x * point x u v ∂μ)
    (hOdd : ∃ f v, compact f ∧ smear f v ≠ 0) :
    ∃ x j k, (P j).comp ((B x j k).comp (P k)) ≠ 0 := by
  classical
  by_contra! hz
  have hp : ∀ x u v, point x u v = 0 := by
    intro x u v
    rw [hForm]
    have h (j k : ℕ) : ⟪P j (u : H), B x j k (P k (v : H))⟫_ℂ = 0 := by
      rw [hAdj]
      have he := DFunLike.congr_fun (hz x j k) (v : H)
      change P j (B x j k (P k (v : H))) = 0 at he
      rw [he, inner_zero_right]
    simp [h]
  obtain ⟨f,v,hf,hv⟩ := hOdd
  have h := hSample f hf (smear f v) v
  simp [hp] at h
  exact hv h

#print axioms pointCornerOfCompactNonzero

end OriginalActualOddPointCorner851
