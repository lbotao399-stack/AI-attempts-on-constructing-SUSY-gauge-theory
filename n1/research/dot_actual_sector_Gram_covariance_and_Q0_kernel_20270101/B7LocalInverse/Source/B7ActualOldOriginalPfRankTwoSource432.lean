import B7ActualOldOriginalAPLocalInverse432
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The literal original Pfaffian generating function with a rank-two
linear-field source. Exact finite congruence, original orientation,
no determinant square-root convention. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign
open scoped Matrix BigOperators
variable {N:ℕ}
abbrev OMat (N:ℕ):=Matrix (Fin N) (Fin N) ℂ

def rankTwoSource (f g:Fin N→ℂ):OMat N:=Matrix.vecMulVec f g-Matrix.vecMulVec g f

theorem skew_self_dot (A:OMat N)(u:Fin N→ℂ)(hs:Aᵀ= -A):u⬝ᵥ (A*ᵥu)=0:=by
  have h:=Matrix.dotProduct_transpose_mulVec A u u
  rw [hs,Matrix.neg_mulVec,dotProduct_neg] at h
  have hh:(2:ℂ)*(u⬝ᵥ (A*ᵥu))=0:=by linear_combination -h
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem det_rankOne_identity (u v:Fin N→ℂ):
    (1+Matrix.vecMulVec u v).det=1+v⬝ᵥu:=by
  have h:(Matrix.replicateCol Unit u*Matrix.replicateRow Unit v)=Matrix.vecMulVec u v:=by
    ext i j;simp [Matrix.mul_apply,Matrix.vecMulVec_apply]
  rw [←h]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow (ι:=Unit) u v

theorem actual_pf_rankTwo_source_exact (hN:Even N)(A:OMat N)(hs:Aᵀ= -A)(hu:IsUnit A)
    (f g:Fin N→ℂ)(t:ℂ):
    pfaffianOrdered N (A+t • rankTwoSource f g)=
      (1+t*(g⬝ᵥ(A⁻¹*ᵥf)))*pfaffianOrdered N A:=by
  let u:=A⁻¹*ᵥf
  let X:=Matrix.vecMulVec u g
  let T:OMat N:=1+t • X
  have hAu:A*ᵥu=f:=by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_mulVec]
  have hAX:A*X=Matrix.vecMulVec f g:=by unfold X;rw [Matrix.mul_vecMulVec,hAu]
  have hXA:Xᵀ*A= -(Matrix.vecMulVec g f):=by
    calc
      _= -((A*X)ᵀ):=by rw [Matrix.transpose_mul,hs,Matrix.mul_neg,neg_neg]
      _= -(Matrix.vecMulVec g f):=by rw [hAX,Matrix.transpose_vecMulVec]
  have hdot:u⬝ᵥf=0:=by rw [←hAu];exact skew_self_dot A u hs
  have hquad:Xᵀ*A*X=0:=by
    rw [hXA,neg_mul]
    unfold X
    rw [Matrix.vecMulVec_mul_vecMulVec,dotProduct_comm f u,hdot,zero_smul,Matrix.vecMulVec_zero,neg_zero]
  have hT:Tᵀ*A*T=A+t • rankTwoSource f g:=by
    have e1:Tᵀ*A=A+t • (Xᵀ*A):=by
      unfold T;rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,add_mul,one_mul,smul_mul_assoc]
    rw [e1]
    unfold T rankTwoSource
    rw [mul_add,mul_one,mul_smul_comm,add_mul,smul_mul_assoc,hAX,hquad,smul_zero,add_zero,hXA]
    module
  have hdet:T.det=1+t*(g⬝ᵥu):=by
    unfold T X
    rw [←Matrix.smul_vecMulVec,det_rankOne_identity,dotProduct_smul]
    rfl
  rw [←hT,pf_congr_even hN,hdet]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_pf_rankTwo_source_exact
