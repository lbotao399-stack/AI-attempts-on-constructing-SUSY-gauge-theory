import LiftTest

/-! Restriction of the gapped Wilson kernel to an isometric summand,
and an orthogonal resolution of finite nullity. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J C : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem restrict_safe [Nonempty I] [Nonempty J] (W : WilsonFrame I) (B : WilsonFrame J)
    (X : Matrix I J ℂ) (safe : Safe W.H) (unit : Xᴴ * X = 1)
    (hw : W.H * X = X * B.H) : Safe B.H := by
  refine ⟨B.selfadjoint, B.bounded.trans (by norm_num), ?_⟩
  have pos := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr safe.margin)
  have q := Matrix.nonneg_iff_posSemidef.mpr (pos.conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, across_pow _ _ X hw,
    ← Matrix.mul_assoc, unit, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, unit] at q
  exact sub_nonneg.mp q

variable [Fintype C] [DecidableEq C]

def split_kernel (D : Op I) (B : C → Op J) (X : C → Matrix I J ℂ)
    (unit : ∀ c d, (X c)ᴴ * X d = if c = d then 1 else 0)
    (total : ∑ c, X c * (X c)ᴴ = 1)
    (into : ∀ c, D * X c = X c * B c)
    (back : ∀ c, B c * (X c)ᴴ = (X c)ᴴ * D) :
    LinearMap.ker (Matrix.mulVecLin D) ≃ₗ[ℂ]
      ((c : C) → LinearMap.ker (Matrix.mulVecLin (B c))) := by
  let K := LinearMap.ker (Matrix.mulVecLin D)
  let P := fun c => LinearMap.ker (Matrix.mulVecLin (B c))
  have hk (v : K) (c : C) : (X c)ᴴ *ᵥ v.val ∈ P c := by
    change B c *ᵥ (X c)ᴴ *ᵥ v.val = 0
    rw [Matrix.mulVec_mulVec,back,← Matrix.mulVec_mulVec,
      show D *ᵥ v.val = 0 from v.property,Matrix.mulVec_zero]
  let read : K →ₗ[ℂ] ((c : C) → P c) :=
    LinearMap.pi fun c => ((Matrix.mulVecLin (X c)ᴴ).comp K.subtype).codRestrict (P c)
      (fun v => hk v c)
  refine LinearEquiv.ofBijective read ⟨?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have r (c : C) : (X c)ᴴ *ᵥ v.val = 0 := congrArg Subtype.val (congrFun hv c)
    apply Subtype.ext
    change v.val = 0
    rw [← Matrix.one_mulVec v.val,← total,Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun c _ => by rw [← Matrix.mulVec_mulVec,r,Matrix.mulVec_zero]
  intro w
  let v := ∑ c, X c *ᵥ (w c).val
  have hv : v ∈ K := by
    change D *ᵥ (∑ c, X c *ᵥ (w c).val) = 0
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.mulVec_mulVec,into,← Matrix.mulVec_mulVec,
      show B c *ᵥ (w c).val = 0 from (w c).property,Matrix.mulVec_zero]
  refine ⟨⟨v,hv⟩,?_⟩
  funext c
  apply Subtype.ext
  change (X c)ᴴ *ᵥ (∑ d, X d *ᵥ (w d).val) = (w c).val
  rw [Matrix.mulVec_sum,Finset.sum_eq_single c]
  · rw [Matrix.mulVec_mulVec,unit,if_pos rfl,Matrix.one_mulVec]
  · intro d _ ne
    rw [Matrix.mulVec_mulVec,unit,if_neg ne.symm,Matrix.zero_mulVec]
  simp

theorem split_nullity (D : Op I) (B : C → Op J) (X : C → Matrix I J ℂ)
    (unit : ∀ c d, (X c)ᴴ * X d = if c = d then 1 else 0)
    (total : ∑ c, X c * (X c)ᴴ = 1)
    (into : ∀ c, D * X c = X c * B c)
    (back : ∀ c, B c * (X c)ᴴ = (X c)ᴴ * D) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin D)) =
      ∑ c, Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (B c))) := by
  rw [(split_kernel D B X unit total into back).finrank_eq,Module.finrank_pi_fintype]

#print axioms restrict_safe
#print axioms split_kernel
#print axioms split_nullity
end Actual1655.EvenFlux
