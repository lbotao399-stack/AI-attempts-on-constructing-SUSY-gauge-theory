import YM.CF.Scree.Locus
import YM.CF.Pastry.Bliss
/-! Original scalar extraction from the exact tank on a normalized
relative Sea. Proof is the literal original Vp929/Budget/Offset
erase/column_head/testTank argument, kept independent of the
subsequent interacting costs. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Scree Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {J:Type*}[LinearOrder J][Fintype J]{P:Op J}{p:Wave J}
theorem actualPortSeaDrawErase432(A:IsStarProjection P)(h:Sea P p)(i:LeanV J):
    acts (star (drawT P i)) p=0:=by
  unfold drawT;split
  · rw [seekF,prong_p]; exact tars A h.1 (by rw [←act_mul,mul_sub,mul_one,A.isIdempotentElem.eq,sub_self,act_zero])
  rw [hideF,prong_t,remove,star_star];exact tarp A h.1 (by rw [←act_mul,A.isIdempotentElem.eq])
theorem actualPortColumnHead432 {I:Type*}[LinearOrder I][Fintype I]{K:Type*}[Monoid K]
    (F:I→K){b:Finset I}(hb:b≠∅):∃i c,Scree.column F b=F i*c:=by
  unfold Scree.column
  cases hp:b.sort (·≤·) with
  | nil=>have ht:=congrArg List.length hp;simp [hb] at ht
  | cons i L=>exact ⟨i,_,rfl⟩
theorem actualPortSeaTankRead432(A:IsStarProjection P)(h:Sea P p)(r:ribbon J):
    inner ℂ p (acts (tank P r) p)=pane r:=by
  rw [tank,act_sum,inner_sum,Finset.sum_eq_single ∅]
  · rw [act_smul,inner_smul_right,Scree.column];simp [inner_self_eq_norm_sq_to_K,h.2];rfl
  · intro b _ hb
    obtain ⟨i,c,hx⟩:=actualPortColumnHead432 (drawT P) hb
    rw [act_smul,inner_smul_right,hx,act_mul,←act_inner,actualPortSeaDrawErase432 A h,inner_zero_left,mul_zero]
  simp
theorem actualPortSeaTankExpRead432(A:IsStarProjection P)(h:Sea P p)(V:ribbon J):
    inner ℂ p (acts (tank P (exp V)) p)=Complex.exp (pane V):=by
  rw [actualPortSeaTankRead432 A h,paneExp]
end
end Paper
#print axioms Paper.actualPortSeaDrawErase432
#print axioms Paper.actualPortSeaTankRead432
#print axioms Paper.actualPortSeaTankExpRead432
