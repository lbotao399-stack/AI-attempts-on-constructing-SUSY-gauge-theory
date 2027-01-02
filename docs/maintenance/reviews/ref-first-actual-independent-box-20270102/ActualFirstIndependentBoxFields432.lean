import ActualFirstLocalPrimitiveSplitBox432
/-! Native source candidate. Split the exact previous record; not a
supplied hInner/hAnn/hReserve. The exact physical six-row expressions
and local all-array Box inputs remain the genuine premises. -/
namespace XuGap.ActualFirstLocalPrimitiveOwner432
open XuGap.ActualLocalOwnerClosureRawMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualCompleteFineReserve851 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851
 ActualOwnerFineFromCarry851 ActualOwnerRawFromNative851 ActualNativeOwnerRawReserve851
 ActualNativeOwnerSupport851 ActualNativeOwnerSeedCount851 ActualVeryLargeSeedPrice851
 ActualAffectedSeedLossAbsorption851 ActualOwnerSeedAbsorption851 ActualOwnerLossPartition851
 ActualFlagWitnessShare851 ActualNativeFaceSelectorBall851 ActualLocalOwnerRawSeed851
 ActualFailedSelectorWitnessPrice851 ActualOwnerAllFlaggedMagnitude851 ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))


structure IndependentActualBoxFields (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(W δc μ:ℝ) where
  box : C→Finset F
  bd : C→Finset B
  k : ℝ
  Lfr : ℝ
  Lfc : ℝ
  Lnr : ℝ
  Lnc : ℝ
  hk : 0≤k
  hμ : 0≤μ
  hLfr : 0≤Lfr
  hLfc : 0≤Lfc
  hLnr : 0≤Lnr
  hLnc : 0≤Lnc
  hBox : ∀ z:C×Fin 3,z.1∈Ac→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z
  hFr : ∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr
  hFc : ∀ p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc
  hNr : ∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr
  hNc : ∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc
  hOwnF : ∀ q∈Ac,∀ p∈box q,X.t<chord (X.fineGroup p)→p∈Af
  hOwnB : ∀ q∈Ac,∀ b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab
  hBoxSmall : X.t*Lfr+(2*W*X.t)*Lnr≤δc/2
  hMedium : μ*X.t≤X.cdc*X.tc/4
  hFineMag : μ*(2*Lfc)≤X.bf/4
  hNoiseMag : μ*(Lnc/W)≤X.κ/4


def IndependentActualBoxFields.asPrevious
    {Af:Finset F}{Ab:Finset B}{Ac:Finset C}{Ak:Finset K}{G:Finset Flag}{c μ:ℝ}
    (p:BeforeActualBoxPrimitives X Af Ab Ac Ak G c μ)
    (b:IndependentActualBoxFields X Af Ab Ac p.W p.δc μ):
    ActualBoxFields X Af Ab Ac Ak G c μ p where
  box:=b.box
  bd:=b.bd
  k:=b.k
  Lfr:=b.Lfr
  Lfc:=b.Lfc
  Lnr:=b.Lnr
  Lnc:=b.Lnc
  hk:=b.hk
  hμ:=b.hμ
  hLfr:=b.hLfr
  hLfc:=b.hLfc
  hLnr:=b.hLnr
  hLnc:=b.hLnc
  hBox:=b.hBox
  hFr:=b.hFr
  hFc:=b.hFc
  hNr:=b.hNr
  hNc:=b.hNc
  hOwnF:=b.hOwnF
  hOwnB:=b.hOwnB
  hBoxSmall:=b.hBoxSmall
  hMedium:=b.hMedium
  hFineMag:=b.hFineMag
  hNoiseMag:=b.hNoiseMag

end
end XuGap.ActualFirstLocalPrimitiveOwner432
