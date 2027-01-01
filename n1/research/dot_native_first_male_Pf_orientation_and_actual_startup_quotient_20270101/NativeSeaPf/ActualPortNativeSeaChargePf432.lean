import ActualPortOrientedSeaPf432
import ActualPortPfCc432
/-! Exact oriented comparison with the actual native target charge
`C*grading*D`. The lower sign is essential and is carried in L. For the
constant real skew pairing, conjugation relates P C Pᵀ to C P.
The normalization is the fixed charge Pfaffian, not an arbitrary phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

theorem actualPortNativeSeaChargePf432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hr:P.trace=(s.card:ℂ))(hC:Cᵀ= -C)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hBC:Commute (cutM s) C)(href:‖pf C s‖=1):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    pf (C*G*D) univ=
      pf (C*G) univ*star (inner ℂ (filled B C) (filled P C)):=by
  intro B G D
  let Q:=1-B
  let L:= -(Q*C)
  have hB:B*B=B:=(cutM_idp s).1
  have hBt:Bᵀ=B:=self_t s
  have hPcc:cc P=Pᵀ:=by rw [cc,hP.isSelfAdjoint.star_eq]
  have hPCP:P*C*Pᵀ=P*C:=by rw [←hPcc,mul_assoc,←hPC,←mul_assoc,hP.isIdempotentElem.eq]
  have hBcb:B*C*Bᵀ=B*C:=by rw [hBt,mul_assoc,←hBC.eq,←mul_assoc,hB]
  have hL:∀i j,i∈s∨j∈s→L i j=0:=by
    intro i j h
    have hleft:Q= cutM sᶜ:=by
      ext i j
      simp [Q,B,cutM,Matrix.diagonal_apply,Matrix.one_apply,Finset.mem_compl] <;> split_ifs <;> ring
    rcases h with hi|hj
    · rw [show L= -(cutM sᶜ*C) by rw [←hleft],Matrix.neg_apply,cutM,Matrix.diagonal_mul]
      simp [hi]
    · rw [show L= -(C*cutM sᶜ) by rw [←hleft]; unfold L Q; congr 1; rw [sub_mul,mul_sub,one_mul,mul_one,hBC.eq],Matrix.neg_apply,cutM,Matrix.mul_diagonal]
      simp [hj]
  have hPc:cc (P*C)=C*P:=by
    have hh:=congrArg cc hPC
    simpa only [cc_mul,hCr,cc_cc] using hh
  have hLc:cc L=L:=by simp [L,Q,B,cut_real,hCr]
  have hD: C*G*D=cc (L+P*C*Pᵀ):=by
    rw [hPCP,cc_add,hLc,hPc]
    unfold L Q G D
    rw [mul_assoc C]
    rw [show (B-(1-B))*(B*P+(1-B)*(1-P))=P+B-1 by
      calc
        _=(B*B)*P+(B-B*B)*(1-P)-(B-B*B)*P-(1-B-B+B*B)*(1-P):=by noncomm_ring
        _=_:=by simp only [hB,sub_self,zero_mul,add_zero,sub_zero];noncomm_ring]
    calc
      _=C*P+C*B-C:=by noncomm_ring
      _=_:=by rw [←hBC.eq];noncomm_ring
  have hRef:C*G=cc (L+B*C*Bᵀ):=by
    rw [hBcb,cc_add,hLc,show cc (B*C)=B*C by simp [B,cut_real,hCr]]
    unfold L Q G
    calc
      _=C*B+C*B-C:=by noncomm_ring
      _=_:=by rw [←hBC.eq];noncomm_ring
  have hA:(L+P*C*Pᵀ)ᵀ= -(L+P*C*Pᵀ):=by
    rw [hPCP,transpose_add,transpose_mul, hC,hPcc.symm,neg_mul,←hPC]
    -- actual L is skew because B real and commutes C
    have hl:Lᵀ= -L:=by
      unfold L Q
      rw [transpose_neg,transpose_mul,hC,transpose_sub,transpose_one,hBt,neg_mul,neg_neg]
      rw [mul_sub,sub_mul,mul_one,one_mul,hBC.eq]
      noncomm_ring
    rw [hl]
    abel
  have hAref:(L+B*C*Bᵀ)ᵀ= -(L+B*C*Bᵀ):=by
    rw [hBcb,transpose_add,transpose_mul,hC,hBt,neg_mul,←hBC.eq]
    have hl:Lᵀ= -L:=by
      unfold L Q
      rw [transpose_neg,transpose_mul,hC,transpose_sub,transpose_one,hBt,neg_mul,neg_neg]
      rw [mul_sub,sub_mul,mul_one,one_mul,hBC.eq]
      noncomm_ring
    rw [hl]
    change -L+ -(B*C)=-(L+B*C)
    abel
  rw [hD,hRef,actualPortPfCc432 _ hA,actualPortPfCc432 _ hAref]
  rw [actualPortOrientedPfSea432 P C L hP s hr hL href,star_mul]
  simp [B,mul_comm]
end
end Paper
#print axioms Paper.actualPortNativeSeaChargePf432
