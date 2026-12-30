import Mathlib

noncomputable section

namespace OriginalActualColumnPhysicalInverse851

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The actual one-profile derivative in physical units at a stage. -/
def physicalD (D : V →ₗ[ℂ] W) (ρ : ℂ) : V →ₗ[ℂ] W :=
  ρ⁻¹ • D

/-- The original column (6) shift identity, with c=ρ_next/ρ_old,
is an exact physical intertwining once units are restored. -/
theorem physicalForward (D : V →ₗ[ℂ] W)
    (M : V ≃ₗ[ℂ] V) (M' : W ≃ₗ[ℂ] W)
    (ρ σ : ℂ) (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hM : ∀ v, M' (D v) = (σ / ρ) • D (M v)) (v : V) :
    M' (physicalD D σ v) = physicalD D ρ (M v) := by
  simp only [physicalD, LinearMap.smul_apply, map_smul, hM, smul_smul]
  have h : σ⁻¹ * (σ / ρ) = ρ⁻¹ := by field_simp
  rw [h]

/-- The two actual column inverses, not independently re-fitted
matrices, preserve the same physical profile derivative. -/
theorem physicalInverse (D : V →ₗ[ℂ] W)
    (M : V ≃ₗ[ℂ] V) (M' : W ≃ₗ[ℂ] W)
    (ρ σ : ℂ) (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hM : ∀ v, M' (D v) = (σ / ρ) • D (M v)) (v : V) :
    M'.symm (physicalD D ρ v) = physicalD D σ (M.symm v) := by
  apply M'.injective
  rw [M'.apply_symm_apply, physicalForward D M M' ρ σ hρ hσ hM, M.apply_symm_apply]

/-- The physical differential is also unchanged by the common
volume scalar L^-4 in Columns (7). -/
theorem oneActualOrderedInverse (D : V →ₗ[ℂ] W)
    (M : V ≃ₗ[ℂ] V) (M' : W ≃ₗ[ℂ] W)
    (ρ σ vol : ℂ) (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hM : ∀ v, M' (D v) = (σ / ρ) • D (M v)) (v : V) :
    vol • M'.symm (physicalD D ρ v) =
      physicalD D σ (vol • M.symm v) := by
  rw [physicalInverse D M M' ρ σ hρ hσ hM, map_smul]

/-- Actual ordered inverse product. For the interval beginning at
a fixed reference i, reindex s↦i+s. The scalar vol_s is L_{i+s}^-4,
exactly the a-volume factor in the original product (7). -/
def orderedColumn (M : ℕ → V ≃ₗ[ℂ] V) (vol : ℕ → ℂ) :
    ℕ → V → V
  | 0, v => v
  | n+1, v => vol n • (M n).symm (orderedColumn M vol n v)

/-- Whole chronological product: no growth of derivative constants,
and no interchange of the noncommuting matrix factors. -/
theorem orderedColumn_physicalD (D : V →ₗ[ℂ] W)
    (M : ℕ → V ≃ₗ[ℂ] V) (M' : ℕ → W ≃ₗ[ℂ] W)
    (ρ vol : ℕ → ℂ) (hρ : ∀ n, ρ n ≠ 0)
    (hM : ∀ n v, M' n (D v) = (ρ (n+1) / ρ n) • D (M n v))
    (n : ℕ) (v : V) :
    orderedColumn M' vol n (physicalD D (ρ 0) v) =
      physicalD D (ρ n) (orderedColumn M vol n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedColumn, orderedColumn, ih]
    exact oneActualOrderedInverse D (M n) (M' n) (ρ n) (ρ (n+1))
      (vol n) (hρ n) (hρ (n+1)) (hM n) (orderedColumn M vol n v)

#print axioms physicalForward
#print axioms physicalInverse
#print axioms oneActualOrderedInverse
#print axioms orderedColumn_physicalD

end OriginalActualColumnPhysicalInverse851
