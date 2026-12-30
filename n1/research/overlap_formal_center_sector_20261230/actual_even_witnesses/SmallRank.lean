import Reduction

/-! The two kernels agree under the rank-four determinant reduction.
No normalization or isometry assumption on the four columns is needed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def kernel_equiv (X : Plane N) (U : Bkg N) (h : (shifted X U).det ≠ 0) :
    LinearMap.ker (Matrix.mulVecLin (pauliD U)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.mulVecLin (small X U)) := by
  let K := LinearMap.ker (Matrix.mulVecLin (pauliD U))
  let J := LinearMap.ker (Matrix.mulVecLin (small X U))
  let Y := (shifted X U)⁻¹ * X
  have readK (v : Model N → ℂ) (hv : pauliD U *ᵥ v = 0) : Y *ᵥ Xᴴ *ᵥ v = v := by
    have eq : shifted X U *ᵥ v = X *ᵥ Xᴴ *ᵥ v := by
      rw [shifted,Matrix.add_mulVec,hv,zero_add,Matrix.mulVec_mulVec]
    change ((shifted X U)⁻¹ * X) *ᵥ Xᴴ *ᵥ v = v
    rw [← Matrix.mulVec_mulVec,← eq,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]
  have readJ (w : SpinIdx → ℂ) : w ∈ J ↔ Xᴴ *ᵥ Y *ᵥ w = w := by
    change small X U *ᵥ w = 0 ↔ _
    rw [small,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec,eq_comm]
  let read : K →ₗ[ℂ] J := ((Matrix.mulVecLin Xᴴ).comp K.subtype).codRestrict J fun v =>
    (readJ _).mpr (congrArg (fun z => Xᴴ *ᵥ z) (readK v.val v.property))
  refine LinearEquiv.ofBijective read ⟨?_,?_⟩
  · intro v w he
    have eq : Xᴴ *ᵥ v.val = Xᴴ *ᵥ w.val := congrArg Subtype.val he
    apply Subtype.ext
    exact (readK v.val v.property).symm.trans ((congrArg (fun z => Y *ᵥ z) eq).trans
      (readK w.val w.property))
  · intro w
    have eq := (readJ w.val).mp w.property
    have back : shifted X U * Y = X := by
      rw [show Y = (shifted X U)⁻¹ * X from rfl,← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]
    have hy : Y *ᵥ w.val ∈ K := by
      change pauliD U *ᵥ (Y *ᵥ w.val) = 0
      have e := congrArg (fun A => A *ᵥ w.val) back
      have r : (X * Xᴴ) *ᵥ (Y *ᵥ w.val) = X *ᵥ w.val := by
        rw [← Matrix.mulVec_mulVec,eq]
      rw [← Matrix.mulVec_mulVec,shifted,Matrix.add_mulVec,r] at e
      exact add_right_cancel (e.trans (zero_add _).symm)
    exact ⟨⟨Y *ᵥ w.val,hy⟩,Subtype.ext eq⟩

theorem kernelDim_small (X : Plane N) (U : Bkg N) (h : (shifted X U).det ≠ 0) :
    kernelDim U 0 = Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (small X U))) := by
  rw [kernelDim,zero_smul,sub_zero]
  exact (kernel_equiv X U h).finrank_eq

theorem small_rank (X : Plane N) (U : Bkg N) (h : (shifted X U).det ≠ 0) :
    kernelDim U 0 ≤ 4 ∧ (kernelDim U 0 = 4 → small X U = 0) := by
  rw [kernelDim_small X U h]
  have dim4 : Module.finrank ℂ (SpinIdx → ℂ) = 4 := by simp [SpinIdx]
  refine ⟨(Submodule.finrank_le _).trans dim4.le,?_⟩
  intro eq
  have z := LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq (eq.trans dim4.symm))
  apply Matrix.mulVec_injective
  funext w
  rw [Matrix.zero_mulVec]
  exact DFunLike.congr_fun z w

#print axioms kernel_equiv
#print axioms kernelDim_small
#print axioms small_rank
end Actual1655.EvenFlux
