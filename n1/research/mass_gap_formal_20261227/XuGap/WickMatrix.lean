import XuGap.OrbitalLift

/-!
# Rotation matrices in Wick coordinates, including the time convention
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


abbrev CartMatrix := Fin 4 → Fin 4 → ℂ

def wickCoord (w : Momentum) (j : Fin 4) := wickHalf 0 j * (w j:ℂ)

def wickMatrix (S : Momentum ≃ₗᵢ[ℝ] Momentum) (j k : Fin 4) :=
  wickCoord (S (euclidAxis k)) j / wickHalf 0 k

theorem wickMatrix_column (S : Momentum ≃ₗᵢ[ℝ] Momentum) (j k : Fin 4) :
    wickMatrix S j k * wickHalf 0 k = wickCoord (S (euclidAxis k)) j :=
  div_mul_cancel₀ _ (wickHalf_zero k)

theorem wickMatrix_apply (S : Momentum ≃ₗᵢ[ℝ] Momentum) (j : Fin 4) (w : Momentum) :
    (∑ k, wickMatrix S j k * wickCoord w k) = wickCoord (S w) j := by
  have h := congrArg S (sum_axes w)
  simp only [map_sum,map_smul] at h
  have a := congrArg (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ) h
  rw [map_sum] at a
  change ∑ k, w k * S (axis k) j = S w j at a
  unfold wickCoord
  rw [← a, Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc,wickMatrix_column,wickCoord,euclidAxis_eq,Complex.ofReal_mul]
  ring

#print axioms XuGap.wickMatrix_column
#print axioms XuGap.wickMatrix_apply

end XuGap
