import ActualPortNativeSeaChargePf432
/-! All-rank undivided native unmarked sea identity. A projected pair
wave below reference rank vanishes on every superset of the reference
occupation; the supported complementary Gaussian cannot fill that
missing occupation. Complement both projections and reverse C for the
opposite rank inequality, preserving the actual native CGD kernel. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 700000

theorem actualPortNativePfUnderRank432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)(r:ℕ)
    (hr:P.trace=(r:ℂ))(hlt:r<s.card)(hC:Cᵀ= -C)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hBC:Commute (cutM s) C):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    pf (C*G*D) univ=0:=by
  intro B G D
  let Q:=1-B
  let L:= -(Q*C)
  have hB:B*B=B:=(cutM_idp s).1
  have hBt:Bᵀ=B:=self_t s
  have hPcc:cc P=Pᵀ:=by rw [cc,hP.isSelfAdjoint.star_eq]
  have hPCP:P*C*Pᵀ=P*C:=by rw [←hPcc,mul_assoc,←hPC,←mul_assoc,hP.isIdempotentElem.eq]
  have hL:∀i j,i∈s∨j∈s→L i j=0:=by
    intro i j h
    have hleft:Q=cutM sᶜ:=by ext i j;simp [Q,B,cutM,Matrix.diagonal_apply,Matrix.one_apply,Finset.mem_compl] <;> split_ifs <;> ring
    rcases h with hi|hj
    · rw [show L= -(cutM sᶜ*C) by rw [←hleft],Matrix.neg_apply,cutM,Matrix.diagonal_mul]
      simp [hi]
    · rw [show L= -(C*cutM sᶜ) by rw [←hleft]; unfold L Q; congr 1;rw [sub_mul,mul_sub,one_mul,mul_one,hBC.eq],Matrix.neg_apply,cutM,Matrix.mul_diagonal]
      simp [hj]
  have hPc:cc (P*C)=C*P:=by
    have hh:=congrArg cc hPC
    simpa only [cc_mul,hCr,cc_cc] using hh
  have hLc:cc L=L:=by simp [L,Q,B,cut_real,hCr]
  have hD:C*G*D=cc (L+P*C*Pᵀ):=by
    rw [hPCP,cc_add,hLc,hPc]
    unfold L Q G D
    rw [mul_assoc C]
    rw [show (B-(1-B))*(B*P+(1-B)*(1-P))=P+B-1 by
      calc _=(B*B)*P+(B-B*B)*(1-P)-(B-B*B)*P-(1-B-B+B*B)*(1-P):=by noncomm_ring
           _=_:=by simp only [hB,sub_self,zero_mul,add_zero,sub_zero];noncomm_ring]
    calc _=C*P+C*B-C:=by noncomm_ring
         _=_:=by rw [←hBC.eq];noncomm_ring
  have hl:Lᵀ= -L:=by
    unfold L Q
    rw [transpose_neg,transpose_mul,hC,transpose_sub,transpose_one,hBt,neg_mul,neg_neg]
    rw [mul_sub,sub_mul,mul_one,one_mul,hBC.eq]
    noncomm_ring
  have hA:(L+P*C*Pᵀ)ᵀ= -(L+P*C*Pᵀ):=by
    rw [hPCP,transpose_add,transpose_mul,hC,hPcc.symm,neg_mul,←hPC,hl]
    abel
  rw [hD,actualPortPfCc432 _ hA]
  have hzero:actualPortAboveAgree432 s (pairWave (P*C*Pᵀ)) 0:=by
    intro t ht
    exact actualPortPairWaveProjectionUpperZero432 P C hP r hr t (lt_of_lt_of_le hlt (card_le_card ht))
  have hp:pf (L+P*C*Pᵀ) univ=0:=by
    unfold pf
    rw [←actualPortPairPolyAdd432 (P*C*Pᵀ)]
    rw [actualPortPairPolyAboveAgree432 s L hL _ _ hzero univ (subset_univ s),map_zero]
    rfl
  rw [hp,star_zero]

theorem actualPortNativePfComplement432(P C:Op n)(s:Finset n):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    let Q:=cutM sᶜ
    let G':=Q-(1-Q)
    let D':=Q*(1-P)+(1-Q)*(1-(1-P))
    C*G*D=(-C)*G'*D':=by
  intro B G D Q G' D'
  have hQ:Q=1-B:=by
    ext i j;simp [Q,B,cutM,Matrix.diagonal_apply,Matrix.one_apply,Finset.mem_compl] <;> split_ifs <;> ring
  unfold G D G' D'
  rw [hQ]
  noncomm_ring

theorem actualPortNativePfOffRank432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)(r:ℕ)
    (hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)(hne:r≠s.card)(hC:Cᵀ= -C)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hBC:Commute (cutM s) C):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    pf (C*G*D) univ=0:=by
  intro B G D
  by_cases hlt:r<s.card
  · exact actualPortNativePfUnderRank432 P C hP s r hr hlt hC hCr hPC hBC
  · rw [actualPortNativePfComplement432 P C s]
    have hp:IsStarProjection (1-P):=by
      constructor
      · change (1-P)*(1-P)=1-P
        calc _=1-P-P+P*P:=by noncomm_ring
             _=_:=by rw [hP.isIdempotentElem.eq];noncomm_ring
      · change star (1-P)=1-P
        rw [star_sub,star_one,hP.isSelfAdjoint.star_eq]
    have htr:(1-P).trace=(↑(Fintype.card n-r):ℂ):=by rw [trace_sub,trace_one,hr,Nat.cast_sub hcap]
    have hcard:s.card+sᶜ.card=Fintype.card n:=by simp
    have hQ:cutM sᶜ=1-cutM s:=by ext i j;simp [cutM,Matrix.diagonal_apply,Matrix.one_apply,Finset.mem_compl] <;> split_ifs <;> ring
    apply actualPortNativePfUnderRank432 (1-P) (-C) hp sᶜ (Fintype.card n-r) htr (by omega)
    · rw [transpose_neg,hC,neg_neg]
    · rw [cc_neg,hCr]
    · rw [cc_sub,cc_one,sub_mul,one_mul,mul_neg,mul_sub,mul_one,neg_mul,hPC]
    · rw [hQ]
      show (1-cutM s)*(-C)=(-C)*(1-cutM s)
      rw [sub_mul,mul_sub,one_mul,mul_one,mul_neg,neg_mul,hBC.eq]

theorem actualPortNativeSeaChargePfAll432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)(r:ℕ)
    (hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)(hC:Cᵀ= -C)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hBC:Commute (cutM s) C)(href:‖pf C s‖=1):
    let B:=cutM s
    let G:=B-(1-B)
    let D:=B*P+(1-B)*(1-P)
    pf (C*G*D) univ=pf (C*G) univ*star (inner ℂ (filled B C) (filled P C)):=by
  intro B G D
  by_cases he:r=s.card
  · subst r
    exact actualPortNativeSeaChargePf432 P C hP s hr hC hCr hPC hBC href
  · rw [actualPortNativePfOffRank432 P C hP s r hr hcap he hC hCr hPC hBC]
    have hz:(filled P C).ofLp s=0:=by
      unfold filled
      rw [actualPortLineIsGradeQuant432 P hP r hr hcap,act_mul,selector,cut_apply,if_neg (by simpa using Ne.symm he)]
    have hb:filled B C=pf C s•basisKet s:=by unfold B filled;rw [cutLine,cut_oneAct];rfl
    rw [hb,inner_smul_left,basis_inner,hz,mul_zero,star_zero,mul_zero]
end
end Paper
#print axioms Paper.actualPortNativePfUnderRank432
#print axioms Paper.actualPortNativePfOffRank432
#print axioms Paper.actualPortNativeSeaChargePfAll432
