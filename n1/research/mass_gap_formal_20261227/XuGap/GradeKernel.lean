import XuGap.KernelFill

/-!
# Orthogonal kernel projection at arbitrary pure plus nullity
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem kernelAdjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Submodule ℂ H) [CompleteSpace V] :
    star (V.subtypeL.comp V.orthogonalProjection) = V.subtypeL.comp V.orthogonalProjection := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_orthogonalProjection, Submodule.adjoint_subtypeL]

theorem plusKernel_exists (hp : ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v) :
    ∃ K, plusKernel D K := by
  let V := LinearMap.ker (opB D).toLinearMap
  let K := (opB).symm (V.subtypeL.comp V.orthogonalProjection)
  have he : opB K = V.subtypeL.comp V.orthogonalProjection :=
    (opB).apply_symm_apply _
  have hd : D * K = 0 := by
    apply (opB).injective
    change opB (D * K) = opB 0
    rw [map_mul,he,map_zero]
    apply ContinuousLinearMap.ext
    intro v
    exact (V.orthogonalProjection v).property
  refine ⟨K,?_,?_,hd,?_⟩
  · apply (opB).injective
    change opB (star K) = opB K
    rw [map_star,he]
    exact kernelAdjoint V
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    exact hp _ (by rw [mulVec_mulVec,hd,zero_mulVec])
  · intro v hv
    let e := EuclideanSpace.equiv (FullSlot n) ℂ
    let w := e.symm v
    have hw : w ∈ V := by
      change opB D w = 0
      exact congrArg e.symm hv
    have hh : opB K w = w := by
      rw [he]
      exact Submodule.orthogonalProjection_eq_self_iff.mpr hw
    exact congrArg e hh

end XuGap

#print axioms XuGap.kernelAdjoint
#print axioms XuGap.plusKernel_exists
