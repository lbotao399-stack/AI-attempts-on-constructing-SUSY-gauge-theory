import GsClaim

/-!
# Unitary conjugation of bounded operators preserves their star algebra and norm
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace SectorIntegral
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : K ≃ₗᵢ[ℂ] H)

def pull (B : H →L[ℂ] H) : K →L[ℂ] K :=
  (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B).comp
    U.toContinuousLinearEquiv.toContinuousLinearMap

theorem through (B : H →L[ℂ] H) (x : K) :
    U (pull U B x) = B (U x) := U.apply_symm_apply _

theorem norm_pull (B : H →L[ℂ] H) : ‖pull U B‖ = ‖B‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [← U.norm_map (pull U B z),through,← U.norm_map z]
    exact B.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    obtain ⟨x,rfl⟩ := U.surjective z
    rw [← through,U.norm_map,U.norm_map]
    exact (pull U B).le_opNorm _

variable [CompleteSpace H] [CompleteSpace K]

theorem pull_star (B : H →L[ℂ] H) : pull U (star B) = star (pull U B) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro w
  change ⟪w,pull U B.adjoint z⟫_ℂ = ⟪w,(pull U B).adjoint z⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,← U.inner_map_map,through,
      ContinuousLinearMap.adjoint_inner_right,← U.inner_map_map (pull U B w),through]

def conjugate : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun := pull U
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    exact (through U 0 z).trans (map_zero U).symm
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    exact through U 1 z
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    change U (pull U (A + B) z) = U (pull U A z + pull U B z)
    rw [through,map_add,through,through]
    rfl
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    change U (pull U (A * B) z) = U (pull U A (pull U B z))
    rw [through,through,through]
    rfl
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    change U (pull U (algebraMap ℂ (H →L[ℂ] H) c) z) =
      U ((algebraMap ℂ (K →L[ℂ] K) c) z)
    rw [through,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    exact (map_smul U c z).symm
  map_star' := pull_star U

#print axioms SectorIntegral.pull
#print axioms SectorIntegral.through
#print axioms SectorIntegral.norm_pull
#print axioms SectorIntegral.pull_star
#print axioms SectorIntegral.conjugate
end SectorIntegral
