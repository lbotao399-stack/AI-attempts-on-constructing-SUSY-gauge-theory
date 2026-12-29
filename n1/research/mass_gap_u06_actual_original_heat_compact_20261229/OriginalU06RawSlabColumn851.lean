import XuGap.FieldClosure
namespace XuGap.NativeSchwartz
open scoped InnerProductSpace
noncomputable section
variable {V H:Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (R:V→ₗ[ℂ]H)

def originalU06SlabPreimage851 (w:LinearMap.range R):V := w.property.choose

theorem originalU06SlabPreimage_read851 (w:LinearMap.range R):
    R (originalU06SlabPreimage851 R w)=w.val:=w.property.choose_spec

def originalU06SlabAction851 (A:Module.End ℂ V)
    (hK:∀ u:V,R u=0→R (A u)=0): Module.End ℂ (LinearMap.range R) where
  toFun w:=R.rangeRestrict (A (originalU06SlabPreimage851 R w))
  map_add' := by
    intro u v
    apply Subtype.ext
    change R (A (originalU06SlabPreimage851 R (u+v)))=
      R (A (originalU06SlabPreimage851 R u))+R (A (originalU06SlabPreimage851 R v))
    have h0:R (originalU06SlabPreimage851 R (u+v)-
        (originalU06SlabPreimage851 R u+originalU06SlabPreimage851 R v))=0:=by
      simp only [map_sub,map_add,originalU06SlabPreimage_read851,Submodule.coe_add,sub_self]
    have h:=hK _ h0
    simp only [map_sub,map_add] at h
    exact sub_eq_zero.mp h
  map_smul' := by
    intro c u
    apply Subtype.ext
    change R (A (originalU06SlabPreimage851 R (c • u)))=
      c • R (A (originalU06SlabPreimage851 R u))
    have h0:R (originalU06SlabPreimage851 R (c • u)-c • originalU06SlabPreimage851 R u)=0:=by
      simp only [map_sub,map_smul,originalU06SlabPreimage_read851,Submodule.coe_smul,sub_self]
    have h:=hK _ h0
    simp only [map_sub,map_smul] at h
    exact sub_eq_zero.mp h

theorem originalU06SlabAction_read851 (A:Module.End ℂ V)
    (hK:∀ u:V,R u=0→R (A u)=0) (v:V):
    originalU06SlabAction851 R A hK (R.rangeRestrict v)=R.rangeRestrict (A v):=by
  apply Subtype.ext
  change R (A (originalU06SlabPreimage851 R (R.rangeRestrict v)))=R (A v)
  have h0:R (originalU06SlabPreimage851 R (R.rangeRestrict v)-v)=0:=by
    simp [map_sub,originalU06SlabPreimage_read851,LinearMap.rangeRestrict]
  have h:=hK _ h0
  simp only [map_sub] at h
  exact sub_eq_zero.mp h

variable (A B:Module.End ℂ V)
  (hAdj:∀ u v:V,⟪R (A u),R v⟫_ℂ=⟪R u,R (B v)⟫_ℂ)

include hAdj in
theorem originalU06SlabKernelLeft851 (u:V) (hu:R u=0):R (A u)=0:=by
  have h:=hAdj u (A u)
  rw [hu,inner_zero_left] at h
  exact inner_self_eq_zero.mp h

include hAdj in
theorem originalU06SlabKernelRight851 (u:V) (hu:R u=0):R (B u)=0:=by
  have h:=hAdj (B u) u
  rw [hu,inner_zero_right] at h
  exact inner_self_eq_zero.mp h.symm

def originalU06RawSlabColumn851 : CoreField (LinearMap.range R) where
  act := originalU06SlabAction851 R A (originalU06SlabKernelLeft851 R A B hAdj)
  back := originalU06SlabAction851 R B (originalU06SlabKernelRight851 R A B hAdj)
  formal u v := by
    obtain ⟨u₀,hu⟩:=u.property
    obtain ⟨v₀,hv⟩:=v.property
    have eu : u=R.rangeRestrict u₀ := Subtype.ext hu.symm
    have ev : v=R.rangeRestrict v₀ := Subtype.ext hv.symm
    rw [eu,ev,originalU06SlabAction_read851,originalU06SlabAction_read851]
    exact hAdj u₀ v₀

theorem originalU06RawSlabColumn_read851 (v:V):
    (originalU06RawSlabColumn851 R A B hAdj).act (R.rangeRestrict v)=R.rangeRestrict (A v):=
  originalU06SlabAction_read851 R A (originalU06SlabKernelLeft851 R A B hAdj) v

theorem originalU06RawSlabColumn_backRead851 (v:V):
    (originalU06RawSlabColumn851 R A B hAdj).back (R.rangeRestrict v)=R.rangeRestrict (B v):=
  originalU06SlabAction_read851 R B (originalU06SlabKernelRight851 R A B hAdj) v

#print axioms originalU06SlabAction_read851
#print axioms originalU06SlabKernelLeft851
#print axioms originalU06SlabKernelRight851
#print axioms originalU06RawSlabColumn851
#print axioms originalU06RawSlabColumn_read851
#print axioms originalU06RawSlabColumn_backRead851
end
end XuGap.NativeSchwartz
