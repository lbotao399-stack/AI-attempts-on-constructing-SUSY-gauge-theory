import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
/-! Original active coordinate zero-extension and exact finite
quadratic form restriction, retaining the same full physical
intermediate label space for actual ratio words. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I G:Type}[Fintype I][Fintype G][DecidableEq G]
def actualOldNativeActiveZeroExtension432(active:Finset G)(e:I≃active)(z:I→ℝ):G→ℝ:=
  fun x=>if hx:x∈active then z (e.symm ⟨x,hx⟩) else 0
theorem actualOldNativeActiveZeroExtensionRead432(active:Finset G)(e:I≃active)(z:I→ℝ)(i:I):
    actualOldNativeActiveZeroExtension432 active e z (e i).val=z i:=by
  unfold actualOldNativeActiveZeroExtension432
  rw [dif_pos (e i).property]
  exact congrArg z (e.symm_apply_apply i)
theorem actualOldNativeActiveZeroExtensionSum432(active:Finset G)(e:I≃active)(z:I→ℝ)(v:G→ℝ):
    (∑x:G,actualOldNativeActiveZeroExtension432 active e z x*v x)=
      ∑i:I,z i*v (e i).val:=by
  calc
    _=∑x∈active,actualOldNativeActiveZeroExtension432 active e z x*v x:=by
      symm;apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp [actualOldNativeActiveZeroExtension432,hx]
    _=∑x:active,actualOldNativeActiveZeroExtension432 active e z x.val*v x.val:=
      Finset.sum_subtype _ (by simp) _
    _=∑i:I,actualOldNativeActiveZeroExtension432 active e z (e i).val*v (e i).val:=
      (Equiv.sum_comp e _).symm
    _=_:=by simp_rw [actualOldNativeActiveZeroExtensionRead432]
theorem actualOldNativeActiveZeroExtensionQuadratic432(active:Finset G)(e:I≃active)(z:I→ℝ)(C:Matrix G G ℝ):
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    zz⬝ᵥ(C*ᵥzz)=z⬝ᵥ((C.submatrix (fun i=>(e i).val) (fun i=>(e i).val))*ᵥz):=by
  intro zz
  unfold dotProduct
  rw [actualOldNativeActiveZeroExtensionSum432 active e z]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold Matrix.mulVec dotProduct
  calc
    (∑x:G,C (e i).val x*zz x)=∑x:G,zz x*C (e i).val x:=by
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _
    _=∑j:I,z j*C (e i).val (e j).val:=actualOldNativeActiveZeroExtensionSum432 active e z _
    _=_:=by
      apply Finset.sum_congr rfl
      intro j _
      change z j*C (e i).val (e j).val=C (e i).val (e j).val*z j
      exact mul_comm _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveZeroExtensionQuadratic432
