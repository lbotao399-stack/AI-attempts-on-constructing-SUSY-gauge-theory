import XuGap.NativeGWIndex947
namespace XuGap.NativeBandReducedProjection947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativeGWIndex947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def missingPlus (P F:Submodule ℂ E):Submodule ℂ E:=P ⊓ Fᗮ
def reducedPlus (P F:Submodule ℂ E):Submodule ℂ E:=P ⊓ (missingPlus P F)ᗮ

/-- Actual plus projection on the occupied space, before any
choice of paired coordinates. -/
def occupiedPlusMap (P F:Submodule ℂ E):F→ₗ[ℂ]E:=
  P.subtype.comp (P.orthogonalProjection.toLinearMap.comp F.subtype)

theorem occupiedPlus_apply (P F:Submodule ℂ E) (u:F):
    occupiedPlusMap P F u=(P.orthogonalProjection (u:E):E):=rfl

theorem occupiedPlus_range_le (P F:Submodule ℂ E):
    LinearMap.range (occupiedPlusMap P F)≤reducedPlus P F:=by
  rintro v ⟨u,rfl⟩
  rw [occupiedPlus_apply]
  constructor
  · exact (P.orthogonalProjection (u:E)).property
  · change (P.orthogonalProjection (u:E):E)∈(missingPlus P F)ᗮ
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hp:w∈P:=hw.1
    have hf:w∈Fᗮ:=hw.2
    change ⟪(⟨w,hp⟩:P),P.orthogonalProjection (u:E)⟫_ℂ=0
    rw [P.inner_orthogonalProjection_eq_of_mem_left]
    exact inner_eq_zero_symm.mp ((F.mem_orthogonal w).mp hf _ u.property)

theorem occupiedPlus_injective (P F:Submodule ℂ E) (hminus:F ⊓ Pᗮ=⊥):
    Function.Injective (occupiedPlusMap P F):=by
  apply LinearMap.ker_eq_bot.mp
  ext u
  simp only [LinearMap.mem_ker,Submodule.mem_bot]
  constructor
  · intro h
    rw [occupiedPlus_apply] at h
    have hz:P.orthogonalProjection (u:E)=0:=Subtype.ext h
    have hp:(u:E)∈Pᗮ:=(Submodule.orthogonalProjection_eq_zero_iff (K:=P)).mp hz
    have hP:(u:E)∈F ⊓ Pᗮ:=⟨u.property,hp⟩
    rw [hminus] at hP
    exact Subtype.ext hP
  · intro h
    rw [h,map_zero]

theorem occupiedPlus_range_eq (P F:Submodule ℂ E):
    LinearMap.range (occupiedPlusMap P F)=reducedPlus P F:=by
  let S:=LinearMap.range (occupiedPlusMap P F)
  have hS:S≤reducedPlus P F:=occupiedPlus_range_le P F
  apply le_antisymm hS
  intro r hr
  let w:E:=r-(S.orthogonalProjection r:E)
  have hwS:w∈Sᗮ:=S.sub_orthogonalProjection_mem_orthogonal r
  have hwR:w∈reducedPlus P F:=
    (reducedPlus P F).sub_mem hr (hS (S.orthogonalProjection r).property)
  have hwP:w∈P:=hwR.1
  have hwF:w∈Fᗮ:=by
    apply (F.mem_orthogonal w).mpr
    intro f hf
    have hPf:(P.orthogonalProjection f:E)∈S:=
      ⟨⟨f,hf⟩,rfl⟩
    have horth:=(S.mem_orthogonal w).mp hwS _ hPf
    change ⟪P.orthogonalProjection f,(⟨w,hwP⟩:P)⟫_ℂ=0 at horth
    rw [P.inner_orthogonalProjection_eq_of_mem_right] at horth
    exact horth
  have hwE:w∈missingPlus P F:=⟨hwP,hwF⟩
  have hzero:⟪w,w⟫_ℂ=0:=((missingPlus P F).mem_orthogonal w).mp hwR.2 w hwE
  have hw:w=0:=inner_self_eq_zero.mp hzero
  have he:r=(S.orthogonalProjection r:E):=sub_eq_zero.mp hw
  change r∈S
  rw [he]
  exact (S.orthogonalProjection r).property

end
end XuGap.NativeBandReducedProjection947
#print axioms XuGap.NativeBandReducedProjection947.occupiedPlus_apply
#print axioms XuGap.NativeBandReducedProjection947.occupiedPlus_range_le
#print axioms XuGap.NativeBandReducedProjection947.occupiedPlus_injective
#print axioms XuGap.NativeBandReducedProjection947.occupiedPlus_range_eq
