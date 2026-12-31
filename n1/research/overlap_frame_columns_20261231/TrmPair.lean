import AvProjection

/-!
# A finite averaging identity for two coordinate changes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : GroupPair →* Module.End ℂ V}
    {s : Finset GroupPair} {c : GroupPair → ℂ}

theorem apply_frame (ρ : GroupPair →* Module.End ℂ V) (J : V ≃ₗ[ℂ] W)
    (g : GroupPair) (x : W) :
    inFrame ρ J g x = J (ρ g (J.symm x)) := rfl

def paired (s : Finset GroupPair) (c : GroupPair → ℂ) (A B : GroupPair → Module.End ℂ W) :
    Module.End ℂ W := ∑ g ∈ s, c g • (A g⁻¹).comp (B g)

theorem paired_apply (s : Finset GroupPair) (c : GroupPair → ℂ)
    (A B : GroupPair → Module.End ℂ W) (x : W) :
    paired s c A B x = ∑ g ∈ s, c g • A g⁻¹ (B g x) := by
  simp only [paired,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

theorem paired_frames (s : Finset GroupPair) (c : GroupPair → ℂ)
    (ρ : GroupPair →* Module.End ℂ V) (J K : V ≃ₗ[ℂ] W) (x : W) :
    paired s c (inFrame ρ J) (inFrame ρ K) x =
      J ((∑ g ∈ s, c g • conjugation ρ g)
        (J.symm.toLinearMap.comp K.toLinearMap) (K.symm x)) := by
  simp only [paired_apply,apply_frame,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rfl

theorem paired_self (h : Projects ρ (∑ g ∈ s, c g • conjugation ρ g)) (J : V ≃ₗ[ℂ] W)
    (x : W) : paired s c (inFrame ρ J) (inFrame ρ J) x = x := by
  rw [paired_frames]
  have e : J.symm.toLinearMap.comp J.toLinearMap = 1 := by
    ext v
    exact J.symm_apply_apply v
  rw [e,h.1,J.apply_symm_apply]

theorem paired_equivariant (h : Projects ρ (∑ g ∈ s, c g • conjugation ρ g))
    (J K : V ≃ₗ[ℂ] W) (u : GroupPair) (x : W) :
    paired s c (inFrame ρ J) (inFrame ρ K) (inFrame ρ K u x) =
      inFrame ρ J u (paired s c (inFrame ρ J) (inFrame ρ K) x) := by
  rw [paired_frames,paired_frames,apply_frame,apply_frame,K.symm_apply_apply,
    J.symm_apply_apply,h.2]

#print axioms FrameRotation.apply_frame
#print axioms FrameRotation.paired
#print axioms FrameRotation.paired_apply
#print axioms FrameRotation.paired_frames
#print axioms FrameRotation.paired_self
#print axioms FrameRotation.paired_equivariant
end FrameRotation
