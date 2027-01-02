import YM.CF.Fock.Glacier
/-! Exact original Fock reservoir under true quaternionic projection
and same paired unitary C. No spectral-fit or normalization assumed. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortThermalReservoirExact432(P C:Op n)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hCC:C*star C=1)(hCC':star C*C=1):
    stage P C=C ∧ reserve P C=star C*P ∧ driftB P C=0 ∧ weldB P C=(1-P)*C:=by
  have hp:P*P=P:=hP.isIdempotentElem.eq
  have hc:cc P*cc P=cc P:=by rw [←cc_mul,hp]
  have hQ:(1-P)*C=C*cc (1-P):=by rw [cc_sub,cc_one,sub_mul,one_mul,mul_sub,mul_one,hPC]
  have hQ2:(1-P)*(1-P)=1-P:=by noncomm_ring [hp]
  have hs:stage P C=C:=by
    unfold stage body
    rw [mul_assoc P,←hPC,←mul_assoc,hp,mul_assoc (1-P),←hQ,←mul_assoc,hQ2]
    rw [←add_mul]
    simp
  have hi:C⁻¹=star C:=by
    have hd:IsUnit C.det:=IsUnit.of_mul_eq_one (star C).det (by rw [←det_mul,hCC,det_one])
    calc
      C⁻¹=C⁻¹*(C*star C):=by rw [hCC,mul_one]
      _=star C:=by rw [←mul_assoc,Matrix.nonsing_inv_mul C hd,one_mul]
  have hr:reserve P C=star C*P:=by simp [reserve,hs,hi]
  have hd:driftB P C=0:=by
    rw [driftB,hr]
    calc
      _= -(star C*(P*(C*cc (1-P)))):=by noncomm_ring
      _= -(star C*(P*((1-P)*C))):=by rw [←hQ]
      _= -(star C*((P*(1-P))*C)):=by noncomm_ring
      _=0:=by rw [show P*(1-P)=0 by rw [mul_sub,mul_one,hp,sub_self]];simp
  have hw:weldB P C=(1-P)*C:=by
    rw [weldB,hr]
    have h:C*(star C*P)*C=P*C:=by rw [←mul_assoc C (star C) P,hCC,one_mul]
    rw [h,show C-P*C=(1-P)*C by rw [sub_mul,one_mul]]
    calc
      _=(1-P)*((1-P)*(C*cc (1-P))):=by noncomm_ring
      _=(1-P)*((1-P)*((1-P)*C)):=by rw [←hQ]
      _=((1-P)*(1-P))*((1-P)*C):=by noncomm_ring
      _=(1-P)*C:=by rw [hQ2,←mul_assoc,hQ2]
  exact ⟨hs,hr,hd,hw⟩
end
end Paper
#print axioms Paper.actualPortThermalReservoirExact432
