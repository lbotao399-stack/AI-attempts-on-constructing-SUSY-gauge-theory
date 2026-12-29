import XuGap.OriginalU05OSCompletion851
import Mathlib.LinearAlgebra.Isomorphisms
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
noncomputable section
variable {V H K : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem originalU05SameOSKernel851 (a : V →ₗ[ℂ] H) (b : V →ₗ[ℂ] K)
    (h : ∀ x y, ⟪a x,a y⟫_ℂ = ⟪b x,b y⟫_ℂ) : LinearMap.ker a = LinearMap.ker b := by
  ext x
  simp only [LinearMap.mem_ker]
  have hn : ‖a x‖ = ‖b x‖ := by
    apply le_antisymm
    · apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      have he := congrArg RCLike.re (h x x)
      rw [←norm_sq_eq_re_inner,←norm_sq_eq_re_inner] at he
      nlinarith
    · apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      have he := congrArg RCLike.re (h x x)
      rw [←norm_sq_eq_re_inner,←norm_sq_eq_re_inner] at he
      nlinarith
  calc
    a x = 0 ↔ ‖a x‖ = 0 := norm_eq_zero.symm
    _ ↔ ‖b x‖ = 0 := by rw [hn]
    _ ↔ b x = 0 := norm_eq_zero
def originalU05SameOSWordRange851 (a : V →ₗ[ℂ] H) (b : V →ₗ[ℂ] K)
    (h : ∀ x y, ⟪a x,a y⟫_ℂ = ⟪b x,b y⟫_ℂ) :
    LinearMap.range a ≃ₗᵢ[ℂ] LinearMap.range b := by
  let L := a.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (originalU05SameOSKernel851 a b h)).trans b.quotKerEquivRange)
  have hL (x : V) : (L ⟨a x,⟨x,rfl⟩⟩ : K) = b x := by
    dsimp [L]
    rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivRange_apply_mk]
  refine { toLinearEquiv := L, norm_map' := ?_ }
  rintro ⟨y,x,rfl⟩
  change ‖(L ⟨a x,⟨x,rfl⟩⟩ : K)‖ = ‖a x‖
  rw [hL]
  have he := congrArg RCLike.re (h x x)
  rw [←norm_sq_eq_re_inner,←norm_sq_eq_re_inner] at he
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith))
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith))
theorem originalU05SameOSWordRange_read851 (a : V →ₗ[ℂ] H) (b : V →ₗ[ℂ] K)
    (h : ∀ x y, ⟪a x,a y⟫_ℂ = ⟪b x,b y⟫_ℂ) (x : V) :
    (originalU05SameOSWordRange851 a b h ⟨a x,⟨x,rfl⟩⟩ : K) = b x := by
  unfold originalU05SameOSWordRange851
  simp only [LinearIsometryEquiv.coe_mk,LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivRange_apply_mk]
#print axioms originalU05SameOSKernel851
#print axioms originalU05SameOSWordRange851
#print axioms originalU05SameOSWordRange_read851
end
end XuGap.NativeSchwartz
