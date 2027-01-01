import ActualOldNativeDetWindowLocalGaugeLog432
/-! Genuine color-complete physical midpoint principal diagonal block
conjugacy from the same full physical Gram conjugacy, not inverse
compression of the full inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
variable {E:Type}[Fintype E][DecidableEq E]
variable (S:Finset E)
local notation "Q"=>{x:E//x∈S}
local notation "B"=>actualOldNativePhysicalColorBlock432

theorem actualOldNativeColorBlockPrincipalGauge432(g:E→SU2)(A:Matrix (E×Fin 3) (E×Fin 3) ℝ):
    let a:=fun q:Q×Fin 3=>(q.1.val,q.2)
    (B g*A*(B g)ᵀ).submatrix a a=
      B (fun e:Q=>g e.val)*(A.submatrix a a)*(B (fun e:Q=>g e.val))ᵀ:=by
  intro a
  ext ⟨e,c⟩ ⟨f,d⟩
  have hfull:(B g*A*(B g)ᵀ) (e.val,c) (f.val,d)=
    ∑k:Fin 3,∑j:Fin 3,actualOldNativeAdjointReal432 (g e.val) c k*A (e.val,k) (f.val,j)*actualOldNativeAdjointReal432 (g f.val) d j:=by
    simp [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      Finset.sum_mul,ite_mul,mul_ite,eq_comm]
    rw [Finset.sum_comm]
  have hsub:(B (fun e:Q=>g e.val)*(A.submatrix a a)*(B (fun e:Q=>g e.val))ᵀ) (e,c) (f,d)=
    ∑k:Fin 3,∑j:Fin 3,actualOldNativeAdjointReal432 (g e.val) c k*A (e.val,k) (f.val,j)*actualOldNativeAdjointReal432 (g f.val) d j:=by
    simp [a,actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      Finset.sum_mul,ite_mul,mul_ite,eq_comm]
    rw [Finset.sum_comm]
  exact hfull.trans hsub.symm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorBlockPrincipalGauge432
