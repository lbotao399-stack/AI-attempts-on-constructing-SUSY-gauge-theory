import ActualPortMarkedAuxCore432
/-! The literal native marked kernel is affine in any P, using the
actual cut idempotent only. This small matrix identity avoids a
heavy original marked-poly aggregate import in its replay. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPackedKernelAffine432(s:Finset n)(J P:Op n):
    let B:=cutM sᶜ
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    let C:=J*G
    actualPortMarkedNativeKernel432 J G D=
      fromBlocks (-C) C C (C*(1-B)+J*P-C):=by
  intro B G D C
  have hB:B*B=B:=(cutM_idp sᶜ).isIdempotentElem.eq
  have hG:G*G=1:=by
    unfold G
    calc _=4•(B*B)-4•B+1:=by noncomm_ring
         _=1:=by rw [hB,sub_self,zero_add]
  have hD:D=(1-B)+G*P:=by unfold D G;noncomm_ring
  have hCD:C*D=C*(1-B)+J*P:=by
    rw [hD,mul_add]
    congr 1
    change (J*G)*(G*P)=J*P
    calc _=J*(G*G)*P:=by noncomm_ring
         _=_:=by rw [hG,mul_one]
  unfold actualPortMarkedNativeKernel432
  change fromBlocks (-C) C C (C*(D-1))=_
  rw [mul_sub,mul_one,hCD]
end
end Paper
#print axioms Paper.actualPortHeatPackedKernelAffine432
