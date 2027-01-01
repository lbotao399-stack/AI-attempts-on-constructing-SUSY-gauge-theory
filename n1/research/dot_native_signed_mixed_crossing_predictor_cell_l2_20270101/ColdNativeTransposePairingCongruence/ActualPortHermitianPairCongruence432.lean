import YM.CF.Fock.Glacier
/-! Unitary similarity of a physical Hermitian kernel and congruence
of its antisymmetric pairing are distinct transforms; this exact
matrix identity transports the transpose intertwiner. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 350000
variable {n:Type*}[Fintype n][DecidableEq n]

theorem actualPortHermitianPairCongruence432(P:UNI n)(H J J0:Op n)
    (hJ:P.valᵀ*J*P.val=J0)(hH:Hᵀ*J0=J0*H):
    (twist P H)ᵀ*J=J*(twist P H):=by
  have hp:P.val*star P.val=1:=P.property.2
  have hp':star P.val*P.val=1:=P.property.1
  have ht:(star P.val)ᵀ*P.valᵀ=1:=by
    have h:=congrArg Matrix.transpose hp
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using h
  have hj₁:P.valᵀ*J=J0*star P.val:=by
    rw [←hJ,mul_assoc,mul_assoc,hp,mul_one]
  have hj₂:J*P.val=(star P.val)ᵀ*J0:=by
    rw [←hJ]
    calc _=(((star P.val)ᵀ)*P.valᵀ)*(J*P.val):=by rw [ht,one_mul]
         _=_:=by noncomm_ring
  rw [twist_formula,Matrix.transpose_mul,Matrix.transpose_mul]
  calc
    _=(star P.val)ᵀ*Hᵀ*(P.valᵀ*J):=by noncomm_ring
    _=(star P.val)ᵀ*(Hᵀ*J0)*star P.val:=by rw [hj₁];noncomm_ring
    _=(star P.val)ᵀ*(J0*H)*star P.val:=by rw [hH]
    _=(J*P.val)*H*star P.val:=by rw [hj₂];noncomm_ring
    _=_:=by noncomm_ring
end
end Paper
#print axioms Paper.actualPortHermitianPairCongruence432
