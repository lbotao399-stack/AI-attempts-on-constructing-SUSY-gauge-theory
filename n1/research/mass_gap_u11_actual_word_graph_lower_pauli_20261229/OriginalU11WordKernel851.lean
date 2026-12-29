import XuGap.OriginalU11JointApprox851

/-! The literal OS-null word quotient for original fluxes. Reflected
word adjointness proves that both charge maps preserve the kernel
before constructing any global physical operator. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup V] [Module ℂ V]
  (S:JointSpectrum H)
variable (L:V→ₗ[ℂ]S.resolution.smooth) (q b:Module.End ℂ V)

theorem originalWordFlux_kernelQ851
    (hAdj:∀ u v:V,⟪(L (q u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (b v):H)⟫_ℂ)
    (u:V) (hu:L u=0):L (q u)=0:=by
  have h:=hAdj u (q u)
  rw [hu,Submodule.coe_zero,inner_zero_left] at h
  apply Subtype.ext
  exact inner_self_eq_zero.mp h

theorem originalWordFlux_kernelBar851
    (hAdj:∀ u v:V,⟪(L (q u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (b v):H)⟫_ℂ)
    (u:V) (hu:L u=0):L (b u)=0:=by
  have h:=hAdj (b u) u
  rw [hu,Submodule.coe_zero,inner_zero_right] at h
  apply Subtype.ext
  exact inner_self_eq_zero.mp h.symm

def originalWordPreimage851 (w:LinearMap.range L):V := w.property.choose

theorem originalWordPreimage_read851 (w:LinearMap.range L):
    L (originalWordPreimage851 S L w)=w.val:=w.property.choose_spec

variable (hKernel:∀ u:V,L u=0→L (q u)=0)

def originalWordActionOnImage851 : LinearMap.range L →ₗ[ℂ] S.resolution.smooth where
  toFun := fun w=>L (q (originalWordPreimage851 S L w))
  map_add' := by
    intro u v
    have h0:L (originalWordPreimage851 S L (u+v)-
        (originalWordPreimage851 S L u+originalWordPreimage851 S L v))=0:=by
      simp only [map_sub,map_add,originalWordPreimage_read851,Submodule.coe_add,sub_self]
    have h:=hKernel _ h0
    simp only [map_sub,map_add] at h
    exact sub_eq_zero.mp h
  map_smul' := by
    intro c u
    have h0:L (originalWordPreimage851 S L (c • u)-c • originalWordPreimage851 S L u)=0:=by
      simp only [map_sub,map_smul,originalWordPreimage_read851,Submodule.coe_smul,sub_self]
    have h:=hKernel _ h0
    simp only [map_sub,map_smul] at h
    exact sub_eq_zero.mp h

theorem originalWordActionOnImage_read851 (v:V):
    originalWordActionOnImage851 S L q hKernel (L.rangeRestrict v)=L (q v):=by
  have h0:L (originalWordPreimage851 S L (L.rangeRestrict v)-v)=0:=by
    simp [map_sub,originalWordPreimage_read851,LinearMap.rangeRestrict]
  have h:=hKernel _ h0
  simp only [map_sub] at h
  exact sub_eq_zero.mp h

#print axioms XuGap.NativeSchwartz.originalWordFlux_kernelQ851
#print axioms XuGap.NativeSchwartz.originalWordFlux_kernelBar851
#print axioms XuGap.NativeSchwartz.originalWordActionOnImage851
#print axioms XuGap.NativeSchwartz.originalWordActionOnImage_read851
end XuGap.NativeSchwartz
