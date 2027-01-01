import ActualOldNativeScheduledCenteredPhysicalTransfer432
import ActualOldNativeCenteredCurvatureModes432
import ActualOldNativeCenteredNoiseModes432
import ActualOldNativeEllFourierReceipt432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Direct native uncut flat physical source: true physical curled A;
literal ordered straight sample and an actual coarse endpoint gradient;
no hypothesis that the input has a modal expansion. -/
theorem actualOldNativeScheduledDirectE1Transfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(B0:Site M.val→Fin 4×Fin 3→ℂ)
    (φ:Site M.val→Fin 3→ℂ):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℂ:=fun r=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeComplexCurl432 A) f
      | .inr q=>actualOldNativeFlatNoise432 step hNM A B0 φ q
    let E:=actualOldNativeFlatJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeComplexCurl432 B0)
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let bounds:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let row':=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ bounds
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hRow:ActualOldHistUniformRowChoice432 J κmin row:=
    actualOldHistAdjacentRowFineChoice432 J K κmin σ σ' γ bounds hmin hσ
  have hRow':ActualOldHistUniformRowChoice432 K κmin row':=
    actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ bounds hmin hσ'
  have hAo:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκo:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with h|rfl
    · exact hκ s h
    · exact hκs
  have hell:=actualOldNativeEllFourierReceipt432 J steps hA hJ κmin hmin hκ row hRow
  have hellout:=actualOldNativeEllFourierReceipt432 K (steps++[step]) hAo (by omega) κmin hmin hκo row' hRow'
  -- actual adjacent old history and shared row give exactly the outgoing symbol.
  have hOut:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step)
        row.σout row.cdout row.outRoot)):=by
    rw [actualOldHistorySnoc432] at hellout
    exact hellout
  let a:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM A
  let b:=actualOldNativeCoarsePotentialAmp432 B0
  let g:=fun p c=>actualOldNativeFieldAmp432 M (fun x=>φ x c) p
  change actualOldPhysicalComplexAction432 _ _=_
  have he: (fun r:InputRow (RegisteredFace N.val) (RegisteredBond M.val)=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps)
        row.σfine row.cdfine row.fineRoot (actualOldNativeComplexCurl432 A) f
      | .inr q=>actualOldNativeFlatNoise432 step hNM A B0 φ q)=
      (fun r=>match r with
      | .inl f=>actualOldCompleteFineLinearModes432 steps step row a f
      | .inr q=>actualOldCompleteNoiseLinearModes432 step a b g q):=by
    funext r
    cases r with
    | inl f=>exact actualOldNativeFineCurvatureModes432 steps step row hNM hOdd hell A f
    | inr q=>exact actualOldNativeNoiseModes432 step hNM hOdd A B0 φ q
  rw [he]
  have hE:actualOldNativeFlatJCurvature432 (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step)
      row.σout row.cdout row.outRoot (actualOldNativeComplexCurl432 B0)=
      actualOldCompleteCoarseLinearModes432 steps step row b:=by
    funext f
    exact actualOldNativeCoarseCurvatureModes432 steps step row hOut B0 f
  rw [hE]
  exact actualOldNativeScheduledCenteredPhysicalTransfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM a b g
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledDirectE1Transfer432
