import YM.CF.Sedge.Craft
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section
lemma actualPortSeaIntersectionZero432 {I:Type}[Fintype I][LinearOrder I]{P Q:Op I}{p q:Wave I}(hP:IsStarProjection P)(hQ:IsStarProjection Q)(hp:Sea P p)(hq:Sea Q q)(hne:inner ℂ q p≠0)(y:Ket I)(hyP:acts P y=y)(hyQ:acts Q y=0):y=0:=by
 have ha:=tarp hP hp.1 hyP
 have hb:=tars hQ hq.1 hyQ
 have hz:inner ℂ q (acts (remove y*create y+create y*remove y) p)=0:=by
   rw [act_add,inner_add_right,act_mul,ha,map_zero,inner_zero_right,act_mul,←act_inner,show star (create y)=remove y from rfl,hb,inner_zero_left,add_zero]
 rw [car,act_smul,act_one,inner_smul_right] at hz
 exact (inner_self_eq_zero (𝕜:=ℂ)).mp ((mul_eq_zero.mp hz).resolve_right hne)
lemma actualPortSeaBridgeUnit432 {I:Type}[Fintype I][LinearOrder I]{P Q:Op I}{p q:Wave I}(hP:IsStarProjection P)(hQ:IsStarProjection Q)(hp:Sea P p)(hq:Sea Q q)(hne:inner ℂ q p≠0):IsUnit (Q*P+(1-Q)*(1-P)):=by
 let M:=Q*P+(1-Q)*(1-P)
 have hP2:P*P=P:=hP.isIdempotentElem.eq
 have hQ2:Q*Q=Q:=hQ.isIdempotentElem.eq
 have hQperp:(1-Q)*Q=0:=by rw [sub_mul,one_mul,hQ2,sub_self]
 have hM1:Q*M=Q*P:=by unfold M; rw [mul_add,←mul_assoc,hQ2,←mul_assoc,Porth hQ,zero_mul,add_zero]
 have hM2:(1-Q)*M=(1-Q)*(1-P):=by unfold M; rw [mul_add,←mul_assoc,hQperp,zero_mul,←mul_assoc,hQ.one_sub.isIdempotentElem.eq,zero_add]
 have hne':inner ℂ p q≠0:=by intro h;apply hne; rw [←inner_conj_symm q p,h]; simp
 have hker(v:Ket I)(hv:acts M v=0):v=0:=by
   have hyQ:acts Q (acts P v)=0:=by rw [←act_mul,←hM1,act_mul,hv,map_zero]
   have hyP:acts P (acts P v)=acts P v:=by rw [←act_mul,hP2]
   have hy0:=actualPortSeaIntersectionZero432 hP hQ hp hq hne (acts P v) hyP hyQ
   have hzP:acts P (acts (1-P) v)=0:=by rw [←act_mul,Porth hP,act_zero]
   have hzQ0:acts (1-Q) (acts (1-P) v)=0:=by rw [←act_mul,←hM2,act_mul,hv,map_zero]
   rw [act_sub,act_one] at hzQ0
   have hz0:=actualPortSeaIntersectionZero432 hQ hP hq hp hne' (acts (1-P) v) (sub_eq_zero.mp hzQ0).symm hzP
   have hv':acts P v+acts (1-P) v=v:=by rw [act_sub,act_one];abel
   rw [hy0,hz0,zero_add] at hv'; exact hv'.symm
 apply Matrix.mulVec_injective_iff_isUnit.mp
 intro x y hxy
 let v:Ket I:=WithLp.toLp 2 (x-y)
 have hv:acts M v=0:=by
   apply PiLp.ext;intro i;rw [act_at]
   change (M*ᵥ(x-y)) i=0
   rw [Matrix.mulVec_sub,hxy,sub_self]
   rfl
 have h0:=hker v hv
 exact sub_eq_zero.mp (show x-y=0 from congrArg WithLp.ofLp h0)
end
end Paper
#print axioms Paper.actualPortSeaIntersectionZero432
#print axioms Paper.actualPortSeaBridgeUnit432
