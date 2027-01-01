import ActualPortNativeSeaChargePf432

/-! Explicit skewness of both actual native charge quadratics,
independent of their ranks or any Pfaffian nonvanishing. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortNativeChargeSkew432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hBC:Commute (cutM s) C):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    (C*G*D)ᵀ= -(C*G*D) ∧ (C*G)ᵀ= -(C*G) := by
  intro B G D
  have hb:B*B=B:=(cutM_idp s).1
  have ht:Bᵀ=B:=self_t s
  have hpcc:cc P=Pᵀ:=by rw [cc,hP.isSelfAdjoint.star_eq]
  have hcp:Pᵀ*C=C*P:=by
    rw [←hpcc]
    have h:=congrArg cc hPC
    simpa only [cc_mul,hCr,cc_cc] using h
  have hGD:G*D=P+B-1:=by
    unfold G D
    calc
      _=(B*B)*P+(B-B*B)*(1-P)-(B-B*B)*P-(1-B-B+B*B)*(1-P):=by noncomm_ring
      _=_:=by simp only [hb,sub_self,zero_mul,add_zero,sub_zero];noncomm_ring
  constructor
  · rw [mul_assoc,hGD,transpose_mul,transpose_sub,transpose_add,transpose_one,hC,ht]
    rw [mul_neg,sub_mul,add_mul,one_mul,hcp,hBC.eq]
    noncomm_ring
  · unfold G
    rw [transpose_mul,transpose_sub,transpose_sub,transpose_one,ht,hC,mul_neg,sub_mul,sub_mul,one_mul,hBC.eq]
    noncomm_ring
end
end Paper
#print axioms Paper.actualPortNativeChargeSkew432
