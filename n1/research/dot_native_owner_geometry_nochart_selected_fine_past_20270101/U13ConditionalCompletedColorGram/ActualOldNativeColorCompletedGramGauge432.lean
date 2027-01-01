import ActualOldNativePhysicalColorBlockTraceGauge432
/-! Exact full selected Gram congruence once actual color-complete
coefficient map and physical inactive identity are reentered. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
variable {E F:Type}[Fintype E][DecidableEq E][Fintype F][DecidableEq F]
local notation "C"=>E×Fin 3
local notation "J"=>F×Fin 3
local notation "B"=>actualOldNativePhysicalColorBlock432

def actualOldNativeInactiveColorIdentity432(active:E→Bool):Matrix C C ℝ:=
  fun x y=>if active x.1=false∧x=y then 1 else 0

theorem actualOldNativeInactiveColorIdentityCommute432(g:E→SU2)(active:E→Bool):
    B g*actualOldNativeInactiveColorIdentity432 active=actualOldNativeInactiveColorIdentity432 active*B g:=by
  have hDiag:actualOldNativeInactiveColorIdentity432 active=Matrix.diagonal (fun q:C=>if active q.1=false then (1:ℝ) else 0):=by
    ext x y
    by_cases he:x=y
    · subst y;simp [actualOldNativeInactiveColorIdentity432]
    · simp [actualOldNativeInactiveColorIdentity432,Matrix.diagonal_apply,he]
  rw [hDiag]
  ext ⟨e,c⟩ ⟨f,d⟩
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he:e=f
  · subst f;exact mul_comm _ _
  · simp [actualOldNativePhysicalColorBlock432,he]

theorem actualOldNativeColorCompletedGramGauge432(g:E→SU2)(h:F→SU2)(active:E→Bool)
    (L L':Matrix J C ℝ)(hL:L'*B g=B h*L):
    L'ᵀ*L'+actualOldNativeInactiveColorIdentity432 active=
      B g*(Lᵀ*L+actualOldNativeInactiveColorIdentity432 active)*(B g)ᵀ:=by
  let X:=B g
  let Y:=B h
  let P:=actualOldNativeInactiveColorIdentity432 active
  have hx:X*Xᵀ=1:=actualOldNativePhysicalColorBlockRight432 g
  have hy:Yᵀ*Y=1:=actualOldNativePhysicalColorBlockLeft432 h
  have hc:X*P=P*X:=actualOldNativeInactiveColorIdentityCommute432 g active
  change L'*X=Y*L at hL
  have hL':L'=Y*L*Xᵀ:=by rw [←hL,Matrix.mul_assoc,hx,Matrix.mul_one]
  have hp:X*P*Xᵀ=P:=by rw [hc,Matrix.mul_assoc,hx,Matrix.mul_one]
  change L'ᵀ*L'+P=X*(Lᵀ*L+P)*Xᵀ
  rw [hL',Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _=X*(Lᵀ*(Yᵀ*(Y*(L*Xᵀ))))+P:=by simp only [Matrix.mul_assoc]
    _=X*(Lᵀ*(L*Xᵀ))+P:=by rw [←Matrix.mul_assoc Yᵀ Y,hy,Matrix.one_mul]
    _=X*(Lᵀ*L)*Xᵀ+P:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [Matrix.mul_add,Matrix.add_mul,hp]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInactiveColorIdentityCommute432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorCompletedGramGauge432
