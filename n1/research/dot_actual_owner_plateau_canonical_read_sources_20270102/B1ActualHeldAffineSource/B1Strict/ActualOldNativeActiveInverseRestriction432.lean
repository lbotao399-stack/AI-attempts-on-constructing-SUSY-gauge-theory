import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
/-! For a true identity-completed covariance, the precision of the
actual active covariance equals the corresponding full inverse
entries. This holds because inactive cross-block entries are zero,
not by an arbitrary covariance/principal precision substitution. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeActiveInverseRestriction432(C:Matrix G G ℝ)(hC:C.PosDef)
    (active:Finset G)(e:I≃active)
    (hOff:∀i:I,∀x:G,x∉active→C (e i).val x=0)
    (D:Matrix I I ℝ)(hD:∀i j,D i j=C (e i).val (e j).val):
    D⁻¹=(C⁻¹).submatrix (fun i=>(e i).val) (fun i=>(e i).val):=by
  let R:Matrix I I ℝ:=(C⁻¹).submatrix (fun i=>(e i).val) (fun i=>(e i).val)
  have hCR:C*C⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hDR:D*R=1:=by
    ext i j
    rw [Matrix.mul_apply]
    have heq:(∑k:I,D i k*R k j)=∑x:G,C (e i).val x*C⁻¹ x (e j).val:=by
      simp_rw [hD]
      change (∑k:I,C (e i).val (e k).val*C⁻¹ (e k).val (e j).val)=_
      calc
        _=∑x:active,C (e i).val x.val*C⁻¹ x.val (e j).val:=Equiv.sum_comp e _
        _=∑x∈active,C (e i).val x*C⁻¹ x (e j).val:=(Finset.sum_subtype active (by intro x;rfl) (fun x:G=>C (e i).val x*C⁻¹ x (e j).val)).symm
        _=_:=by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx
          rw [hOff i x hx,zero_mul]
    rw [heq,←Matrix.mul_apply,hCR]
    simp only [Matrix.one_apply,Subtype.val_inj,e.injective.eq_iff]
  exact Matrix.inv_eq_right_inv hDR
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveInverseRestriction432
