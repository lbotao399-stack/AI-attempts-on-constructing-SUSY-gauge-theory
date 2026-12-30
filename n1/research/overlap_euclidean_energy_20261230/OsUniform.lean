import OsSpaceClaim

/-!
# A bound on each ordered matrix entry gives a bound for a fixed finite sum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W Y : Type}

theorem uniform (k : Y → W → W → ℂ)
    (h : ∀ a b, ∃ C : ℝ, ∀ y, ‖k y a b‖ ≤ C) (u v : W →₀ ℂ) :
    ∃ C : ℝ, ∀ y, ‖form (k y) u v‖ ≤ C := by
  choose C e using h
  refine ⟨∑ i ∈ u.support, ∑ j ∈ v.support, ‖u i‖ * (‖v j‖ * C i j),?_⟩
  intro y
  unfold form Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  change ‖conj (u i) * (v j * k y i j)‖ ≤ _
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e i j y) (norm_nonneg _))
    (norm_nonneg _)

#print axioms OsReflection.uniform
end OsReflection
