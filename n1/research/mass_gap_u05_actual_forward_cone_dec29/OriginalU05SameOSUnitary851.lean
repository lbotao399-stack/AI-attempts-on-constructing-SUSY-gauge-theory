import XuGap.OriginalU05SameOSWordRange851
import Mathlib.Analysis.InnerProductSpace.LinearPMap
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {V H K:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (a:V→ₗ[ℂ]H) (b:V→ₗ[ℂ]K)
 (h:∀ x y,⟪a x,a y⟫_ℂ=⟪b x,b y⟫_ℂ)

omit [CompleteSpace H] in
theorem originalU05RangeDense851 (ha:DenseRange a):Dense (LinearMap.range a:Set H) := ha

def originalU05SameOSExtension851 (ha:DenseRange a):H→L[ℂ]K :=
  ((LinearMap.range b).subtypeL.comp
    (originalU05SameOSWordRange851 a b h).toLinearIsometry.toContinuousLinearMap).extend
    (LinearMap.range a).subtypeL
    (originalU05RangeDense851 a ha).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing

omit [CompleteSpace H] in
theorem originalU05SameOSExtension_read851 (ha:DenseRange a) (v:V):
    originalU05SameOSExtension851 a b h ha (a v)=b v := by
  have he:=ContinuousLinearMap.extend_eq
    ((LinearMap.range b).subtypeL.comp
      (originalU05SameOSWordRange851 a b h).toLinearIsometry.toContinuousLinearMap)
    (LinearMap.range a).subtypeL
    (originalU05RangeDense851 a ha).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing
    (⟨a v,⟨v,rfl⟩⟩:LinearMap.range a)
  exact he.trans (originalU05SameOSWordRange_read851 a b h v)

omit [CompleteSpace H] in
theorem originalU05SameOSExtension_norm851 (ha:DenseRange a) (v:H):
    ‖originalU05SameOSExtension851 a b h ha v‖=‖v‖ := by
  refine ha.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w=>?_
  rw [originalU05SameOSExtension_read851]
  have he := congrArg RCLike.re (h w w)
  rw [←norm_sq_eq_re_inner,←norm_sq_eq_re_inner] at he
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith))
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith))

def originalU05SameOSUnitary851 (ha:DenseRange a) (hb:DenseRange b):H≃ₗᵢ[ℂ]K := by
  let A:=originalU05SameOSExtension851 a b h ha
  let B:=originalU05SameOSExtension851 b a (fun x y=>(h x y).symm) hb
  have hBA (v:H):B (A v)=v := by
    refine ha.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w=>?_
    simp [A,B,originalU05SameOSExtension_read851]
  have hAB (v:K):A (B v)=v := by
    refine hb.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w=>?_
    simp [A,B,originalU05SameOSExtension_read851]
  exact {toLinearEquiv:={A.toLinearMap with invFun:=B,left_inv:=hBA,right_inv:=hAB}
         norm_map':=originalU05SameOSExtension_norm851 a b h ha}

theorem originalU05SameOSUnitary_read851 (ha:DenseRange a) (hb:DenseRange b) (v:V):
    originalU05SameOSUnitary851 a b h ha hb (a v)=b v :=
  originalU05SameOSExtension_read851 a b h ha v

theorem originalU05SameOSUnitary_intertwine851 (ha:DenseRange a) (hb:DenseRange b)
    (A:H→L[ℂ]H) (B:K→L[ℂ]K) (T:Module.End ℂ V)
    (hA:∀ w,A (a w)=a (T w)) (hB:∀ w,B (b w)=b (T w)) (v:H):
    originalU05SameOSUnitary851 a b h ha hb (A v)=B (originalU05SameOSUnitary851 a b h ha hb v) := by
  refine ha.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w=>?_
  rw [hA,originalU05SameOSUnitary_read851,originalU05SameOSUnitary_read851,hB]

#print axioms originalU05SameOSExtension_read851
#print axioms originalU05SameOSExtension_norm851
#print axioms originalU05SameOSUnitary851
#print axioms originalU05SameOSUnitary_read851
#print axioms originalU05SameOSUnitary_intertwine851
end
end XuGap.NativeSchwartz
