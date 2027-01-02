import OriginalActualAffectedLossFromRows851
import ActualOldLocalAffectedCoarseBoxTransport432

/-! Actual numerical affected loss from literal M_f/M_n, ell_c and
same coarse Box source. All needed source path ownership is explicit
on true nonzero coefficients, and no overall hNumericalAffected
hypothesis remains. Can be supplied by same canonical signed closure. -/
namespace XuGap.ActualAffectedLossFromRows851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
  ActualCompleteFineReserve851 ActualNativeOwnerRawReserve851 ActualAffectedNativeFineSource851
  ActualAffectedNativeFineBound851 ActualAffectedNativeNoiseBound851 ActualAffectedNativeCoarseSource851
  ActualVeryLargeSeedPrice851 ActualOwnerMismatchDefectPrice851 ActualOwnerLossPartition851
  ActualAffectedCoarseBoxPrice851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
def actualOwnerCoarseIdentityCoef432(z:C×Fin 3)(q:C):ℝ:=if z=(q,0) then 1 else 0

theorem actualAffectedDirectCoarseChordPrice432(Af:Finset F)(Ab:Finset B)(Aff:Finset C)
    (box:C→Finset F)(bd:C→Finset B)(k W Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0≤W)(ht:0≤X.t)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀q∈Aff,∀c:Fin 3,chord (X.coarseGroup q)≤fineBoxValue X box k (q,c)+noiseBoxValue X bd (q,c))
    (hFr:∀z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hOwnF:∀q∈Aff,∀p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnN:∀q∈Aff,∀b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab):
    coarseChordTerm X Aff≤(Lfr+2*W*Lnr)*X.t*(Aff.card:ℝ)+
      Lfc*(∑ p∈S X∩Af,chord (X.fineGroup p))+Lnc*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
  classical
  let P:=actualOwnerCoarseIdentityCoef432 (C:=C)
  have ha:∀q:C, |chord (X.coarseGroup q)|=chord (X.coarseGroup q):=fun q=>abs_of_nonneg (show 0≤chord (X.coarseGroup q) from Real.sqrt_nonneg _)
  have hSource:∀q∈Aff,|chord (X.coarseGroup q)|≤∑ z:C×Fin 3,|P z q| * chord (X.coarseGroup z.1):=by
    intro q _
    simp [P,actualOwnerCoarseIdentityCoef432,apply_ite abs,ha,Finset.sum_ite_eq']
  have hProw:∀q∈Aff,∑ z:C×Fin 3,|P z q|≤(1:ℝ):=by
    intro q _
    simp [P,actualOwnerCoarseIdentityCoef432,apply_ite abs,Finset.sum_ite_eq']
  have hPcol:∀z:C×Fin 3,∑ q∈Aff,|P z q|≤(1:ℝ):=by
    intro z
    rcases z with ⟨z,c⟩
    calc
      _≤∑ q:C,|P (z,c) q|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)
      _≤1:=by
        by_cases hc:c=0 <;> simp [P,actualOwnerCoarseIdentityCoef432,apply_ite abs,hc,Prod.mk.injEq,Finset.sum_ite_eq]
  have h:=actualOldCoarseBoxTransportLocal432 X Aff Af Ab P (fun q=>chord (X.coarseGroup q)) box bd k W 1 1 Lfr Lfc Lnr Lnc
    hk hW ht zero_le_one zero_le_one hLfr hLfc hLnr hLnc hSource
    (fun q hq z hn=>by
      have hz:z=(q,0):=by by_contra hz; exact hn (by simp [P,actualOwnerCoarseIdentityCoef432,hz])
      rw [hz]; exact hBox q hq 0)
    hProw hPcol hFr hFc hNr hNc
    (fun q hq f hf hstrong z=>by
      by_cases hz:z=(q,0)
      · right
        rw [hz]
        have hmem:f∉box q:=fun hh=>hf (hOwnF q hq f hh hstrong)
        simp [fineBoxCoef,hmem]
      · left; simp [P,actualOwnerCoarseIdentityCoef432,hz])
    (fun q hq b hb hstrong z=>by
      by_cases hz:z=(q,0)
      · right
        rw [hz]
        have hmem:b∉bd q:=fun hh=>hb (hOwnN q hq b hh hstrong)
        simp [noiseBoxCoef,hmem]
      · left; simp [P,actualOwnerCoarseIdentityCoef432,hz])
  unfold coarseChordTerm
  simp only [ha,one_mul] at h
  linarith only [h]

/-- Exact affected energy coefficients obtained from original actual
positive source prices. These are finite-stage bounds; before-L
uniform constants must be supplied from actual row/carry donors. -/
theorem actualAffectedJointFromRows432(Af:Finset F)(Ab:Finset B)(Aff:Finset C)
    (box:C→Finset F)(bd:C→Finset B)(k δ W T Ccarry Bdef BrowF BcolF BrowN BcolN Lrow Lcol Lcrow Lccol Lfr Lfc Lnr Lnc CountCap:ℝ)
    (ht:0≤X.t)(hTc:0≤X.tc)(hTcFit:X.tc≤2*X.t)(hTcSmall:X.tc≤1)(hcd:0≤X.cdc)(hbc:0≤X.bc)
    (hW:0≤W)(hk:0≤k)(hCcarry:0≤Ccarry)(hBdef:0≤Bdef)
    (hBrF:0≤BrowF)(hBcF:0≤BcolF)(hBrN:0≤BrowN)(hBcN:0≤BcolN)
    (hLr:0≤Lrow)(hLc:0≤Lcol)(hLcr:0≤Lcrow)(hLcc:0≤Lccol)
    (hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)(hCountCap:0≤CountCap)
    (hCarry:∀q:CC C,|carry X.eval q|≤Ccarry*X.t)
    (hDef:∀q∈Aff,∀i:Fin 2,∀a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hMfrow:∀q∈affectedSlots Aff,∑ p:FC F,|X.M (.inl p) q|≤BrowF)
    (hMfcol:∀p:FC F,∑ q:CC C,|X.M (.inl p) q|≤BcolF)
    (hMnrow:∀q∈affectedSlots Aff,∑ p:BC B,|X.M (.inr p) q|≤BrowN)
    (hMncol:∀p:BC B,∑ q:CC C,|X.M (.inr p) q|≤BcolN)
    (hellRow:∀p:F,∀a:Fin 3,∑ z:F×Fin 3,|X.ell (p,a) z|≤Lrow)
    (hellCol:∀z:F×Fin 3,∑ p:F×Fin 3,|X.ell p z|≤Lcol)
    (hellcRow:∀q:C,∀a:Fin 3,∑ z:C×Fin 3,|X.ellc (q,a) z|≤Lcrow)
    (hellcCol:∀z:C×Fin 3,∑ p:C×Fin 3,|X.ellc p z|≤Lccol)
    (hPathF:∀q∈affectedSlots Aff,∀z:F×Fin 3,z.1∉Af→X.t<chord (X.fineGroup z.1)→
      ∀p:FC F,X.M (.inl p) q=0∨fineCoef X z p=0)
    (hPathN:∀q∈affectedSlots Aff,∀b:BC B,b.1∉Ab→2*W*X.t<chord (X.noiseGroup b.1)→X.M (.inr b) q=0)
    (hBox:∀q∈affectedSlots Aff,∀z:C×Fin 3,coarseCoef X z q≠0→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hBoxDirect:∀q∈Aff,∀c:Fin 3,chord (X.coarseGroup q)≤fineBoxValue X box k (q,c)+noiseBoxValue X bd (q,c))
    (hFr:∀z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hPathCF:∀q∈affectedSlots Aff,∀p:F,p∉Af→X.t<chord (X.fineGroup p)→
      ∀z:C×Fin 3,coarseCoef X z q=0∨fineBoxCoef box k p z=0)
    (hPathCN:∀q∈affectedSlots Aff,∀b:B,b∉Ab→2*W*X.t<chord (X.noiseGroup b)→
      ∀z:C×Fin 3,coarseCoef X z q=0∨noiseBoxCoef bd b z=0)
    (hOwnF:∀q∈Aff,∀p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnN:∀q∈Aff,∀b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab)
    (hCount:(Aff.card:ℝ)≤CountCap*((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ)):
    let Bf:=6*BrowF*max (Real.sqrt X.cd) Lrow
    let Bn:=12*W*BrowN*Real.sqrt X.κ
    let Bc:=6*max (Real.sqrt X.cdc) Lcrow*(Lfr+2*W*Lnr)
    let Bbox:=Lfr+2*W*Lnr
    let Ff:=3*BcolF*(Real.sqrt X.cd+Lcol)
    let Nn:=3*BcolN*Real.sqrt X.κ
    let Fc:=(Real.sqrt X.cdc+Lccol)*Lfc
    let Nc:=(Real.sqrt X.cdc+Lccol)*Lnc
    (∑q∈Aff,(coarseLoss X δ q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      (Ccarry*(Ff+Fc)+2*X.bc*Lfc)*fineLinear X Af+
      (Ccarry*(Nn+Nc)+2*X.bc*Lnc)*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      (X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)*X.t^2*CountCap*((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ):=by
  classical
  dsimp only
  have hf:=actualAffectedMfPrice X Af Aff BrowF BcolF Lrow Lcol ht hBrF hBcF hLr hLc hMfrow hMfcol hellRow hellCol hPathF
  have hn:=actualAffectedMnPrice X Ab Aff W BrowN BcolN hW ht hBrN hBcN hMnrow hMncol hPathN
  have hPcol:∀z:C×Fin 3,∑ q∈affectedSlots Aff,|coarseCoef X z q|≤Real.sqrt X.cdc+Lccol:=by
    intro z
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans
      (coarseCoefColumn X z Lccol hellcCol)
  have hc:=actualOldCoarseBoxTransportLocal432 X (affectedSlots Aff) Af Ab (coarseCoef X) X.eval.coarse box bd k W
    (max (Real.sqrt X.cdc) Lcrow) (Real.sqrt X.cdc+Lccol) Lfr Lfc Lnr Lnc hk hW ht
    (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (add_nonneg (Real.sqrt_nonneg _) hLcc)
    hLfr hLfc hLnr hLnc (fun q _=>actualCoarseSource X q) hBox
    (fun q _=>coarseCoefRow X q Lcrow hellcRow) hPcol hFr hFc hNr hNc hPathCF hPathCN
  have hcard:((affectedSlots Aff).card:ℝ)=6*(Aff.card:ℝ):=by simp [affectedSlots,Finset.card_product,Fintype.card_prod,mul_comm]
  rw [hcard] at hc
  have hb:=actualAffectedDirectCoarseChordPrice432 X Af Ab Aff box bd k W Lfr Lfc Lnr Lnc hk hW ht hLfr hLfc hLnr hLnc
    hBoxDirect hFr hFc hNr hNc hOwnF hOwnN
  let Bf:=6*BrowF*max (Real.sqrt X.cd) Lrow
  let Bn:=12*W*BrowN*Real.sqrt X.κ
  let Bc:=6*max (Real.sqrt X.cdc) Lcrow*(Lfr+2*W*Lnr)
  let Bbox:=Lfr+2*W*Lnr
  let Ff:=3*BcolF*(Real.sqrt X.cd+Lcol)
  let Nn:=3*BcolN*Real.sqrt X.κ
  let Fc:=(Real.sqrt X.cdc+Lccol)*Lfc
  let Nc:=(Real.sqrt X.cdc+Lccol)*Lnc
  have hBf:0≤Bf:=by dsimp [Bf];positivity
  have hBn:0≤Bn:=by dsimp [Bn];positivity
  have hBc:0≤Bc:=by dsimp [Bc];positivity
  have hBbox:0≤Bbox:=by dsimp [Bbox];positivity
  have hQuart: X.cdc*X.tc^4/8≤X.cdc*X.t^2:=by
    have hs:=pow_le_pow_left₀ hTc hTcFit 2
    have hsq:=pow_le_pow_left₀ hTc hTcSmall 2
    have hp:0≤X.tc^2:=sq_nonneg _
    have hh:=mul_le_mul_of_nonneg_left hsq hp
    have hx:(X.tc^2)^2≤4*X.t^2:=by nlinarith only [hh,hs]
    nlinarith only [mul_le_mul_of_nonneg_left hx hcd,mul_nonneg hcd (sq_nonneg X.t)]
  have hQ: X.cdc*X.tc^4/8+3*(Ccarry*X.t)^2*Bdef+Ccarry*X.t^2*(Bf+Bn+Bc)+X.bc*X.tc*Bbox*X.t≤
      X.t^2*(X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox):=by
    nlinarith only [hQuart,mul_le_mul_of_nonneg_right hTcFit (mul_nonneg (mul_nonneg hbc hBbox) ht)]
  have hh:=actualAffectedJointPrice X Af Ab Aff δ W T Ccarry Bdef Bf Bn Bc Bbox Ff 0 Fc Lfc 0 Nn Nc Lnc CountCap
    ht hTc hTcFit hcd hbc hCcarry hBdef hLfc hLnc hCountCap hCarry hDef
    (by unfold MfTerm; dsimp [Bf,Ff]; nlinarith only [hf])
    (by unfold MnTerm; dsimp [Bn,Nn]; nlinarith only [hn])
    (by unfold coarseAbsTerm; dsimp [Bc,Fc,Nc]; nlinarith only [hc])
    hb hCount (by positivity) hQ
  simpa only [add_zero,zero_add] using hh
end
end XuGap.ActualAffectedLossFromRows851
#print axioms XuGap.ActualAffectedLossFromRows851.actualAffectedDirectCoarseChordPrice432
#print axioms XuGap.ActualAffectedLossFromRows851.actualAffectedJointFromRows432
