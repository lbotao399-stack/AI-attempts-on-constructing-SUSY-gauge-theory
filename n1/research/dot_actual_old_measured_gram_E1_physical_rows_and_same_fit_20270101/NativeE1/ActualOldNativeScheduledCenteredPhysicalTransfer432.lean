import ActualOldNativeScheduledUncutPhysicalMN432
import ActualOldAdmittedCenteredPhysicalTransfer432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
theorem actualOldNativeScheduledCenteredPhysicalTransfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)
    (γ0:HistAlias M.val→Fin 3→ℂ):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let e:InputRow F B→ℂ:=fun r=>match r with
      | .inl f=>actualOldCompleteFineLinearModes432 steps step row A f
      | .inr q=>actualOldCompleteNoiseLinearModes432 step A B0 γ0 q
    let E:=actualOldCompleteCoarseLinearModes432 steps step row B0
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let bounds:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))) :=
    fun r=>actualOldNativeMfUniformFourierReceipt432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' bounds _ (actualOldCenteredMidResidueAbs432 step.L step.hL r)
  have hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)):=
    actualOldNativeMnUniformFourierReceipt432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
      hmin hκ hκs hσ' bounds
  exact actualOldAdmittedCenteredPhysicalTransfer432 J steps step hA hOdd hL hK hJK hKJ κmin σ σ' γ
    hmin hκ hκs hσ hσ' bounds hNM hMf hMn A B0 γ0
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledCenteredPhysicalTransfer432
