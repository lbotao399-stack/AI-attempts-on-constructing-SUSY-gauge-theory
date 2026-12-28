import XuGap.CoordinateFrame

/-!
# A tensor square changes the axes of the ordered plane rotations
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


def planeTensor (S : Momentum ≃ₗᵢ[ℝ] Momentum) (a i : PlanePair) :=
  S (euclidAxis i.1) a.1 * S (euclidAxis i.2) a.2

theorem planeTensor_orthogonal (S : Momentum ≃ₗᵢ[ℝ] Momentum) (a b : PlanePair) :
    (∑ i, planeTensor S a i * planeTensor S b i) = if a = b then 1 else 0 := by
  unfold planeTensor
  rw [Fintype.sum_prod_type]
  have h := congrArg₂ (· * ·) (euclid_row S a.1 b.1) (euclid_row S a.2 b.2)
  simp only [Finset.sum_mul,Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp [Prod.ext_iff,h₁,h₂]

theorem planeTensor_first (x y w : Momentum) :
    (∑ a : Fin 4, ∑ b : Fin 4, (x a*y b) • (w b • euclidAxis a)) = ⟪y,w⟫_ℝ • x := by
  calc
    _ = ∑ a, ⟪y,w⟫_ℝ • (x a • euclidAxis a) := by
      rw [← euclid_dot]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro b _
      rw [smul_smul,smul_smul]
      ring_nf
    _ = _ := by rw [← Finset.smul_sum, euclid_sum_axes]

#print axioms XuGap.planeTensor_orthogonal
#print axioms XuGap.planeTensor_first

end XuGap
