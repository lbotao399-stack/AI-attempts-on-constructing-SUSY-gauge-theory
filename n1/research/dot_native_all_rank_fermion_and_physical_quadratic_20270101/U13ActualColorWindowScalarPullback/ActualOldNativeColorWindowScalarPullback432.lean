import ActualOldNativeDetWindowColorEquiv432
import ActualOldNativeInstalledDetLocalL1432
/-! The true same physical midpoint window reindexes to retained
physical links ×Fin3. Hence a scalar-color full flat Gram, after
actual window compression and uI, is the same scalar lift, not a
separately fitted flat window. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
theorem actualOldNativeDetFlatWindowScalarPullback432
    (L:ℕ)(r:ℝ)(e:Link N.val)(c:Fin 3)(B:Matrix (Link N.val) (Link N.val) ℝ):
    let P:=actualOldNativeDetWindowPatch432 L r (e,c)
    let Q:=actualOldNativeDetPhysicalLinkWindow432 L r e
    let a:Q×Fin 3→Col:=fun x=>(x.1.val,x.2)
    (actualOldNativeScalarColorLift432 B).submatrix a a=
      actualOldNativeScalarColorLift432 (B.submatrix (fun i:Q=>i.val) (fun i:Q=>i.val)):=by
  rfl
theorem actualOldNativeMatrixReindexInv432 {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]
    (A:Matrix I I ℝ)(e:J≃I)(hA:IsUnit A):
    (A.submatrix e e)⁻¹=(A⁻¹).submatrix e e:=by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.submatrix_mul_equiv _ _ e e e]
  rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
  exact Matrix.submatrix_one e e.injective
theorem actualOldNativeDetWindowSubmatrixReindex432
    (L:ℕ)(r:ℝ)(e:Link N.val)(c:Fin 3)(B:Matrix (Link N.val) (Link N.val) ℝ)(u:ℝ):
    let P:=actualOldNativeDetWindowPatch432 L r (e,c)
    let Q:=actualOldNativeDetPhysicalLinkWindow432 L r e
    let a:Q×Fin 3≃P:=(actualOldNativeDetWindowColorEquiv432 L r e c).symm
    let A:=((actualOldNativeScalarColorLift432 B)+u•(1:Matrix Col Col ℝ)).submatrix
        (fun i:P=>i.val) (fun i:P=>i.val)
    A.submatrix a a=
      actualOldNativeScalarColorLift432 (B.submatrix (fun i:Q=>i.val) (fun i:Q=>i.val)+u•(1:Matrix Q Q ℝ)):=by
  dsimp only
  -- Direct scalar-color entry expression, including the injected uI.
  ext ⟨i,d⟩ ⟨j,f⟩
  simp only [Matrix.submatrix_apply,actualOldNativeDetWindowColorEquivValue432]
  by_cases hc:d=f <;> by_cases hij:i=j <;>
    simp [actualOldNativeScalarColorLift432,Matrix.one_apply,Prod.mk.injEq,hc,hij,Subtype.coe_inj]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetFlatWindowScalarPullback432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMatrixReindexInv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowSubmatrixReindex432
