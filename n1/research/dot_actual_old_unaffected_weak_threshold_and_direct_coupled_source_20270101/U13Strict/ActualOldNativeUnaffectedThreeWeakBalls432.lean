import ActualOldNativeUnaffectedRawPlaquetteCompare432
import ActualOldNativeRawComparisonThreshold432
import ActualOldNativeCommonFrameThreeWeakBallsFromRawComparison432
import ActualOldNativeTreeRelativeFinePlaquettesComplete432

/-! The true original p117 unaffected anchor supplies all three physical
weak balls using the same actual raw U, held W, exact centered copy and
the ORIGINAL predictor Q. The exact raw tree slice is still explicitly
required. The common final gauge is fixed by W, unlike the auxiliary
fine comparison gauge. No global weak-field assumption is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:RawSite M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(W:Config M.val)(a:RawSite M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "Ubar" => centeredReplica (n:=N.val) step.L W
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (tag:RawSite M.val→FrameOrder)

theorem actualOldNativeUnaffectedThreeWeakBalls432
    (q:RawSite M.val)(D K:ℕ)(R A:ℝ)(hA:0≤A)
    (hL2:2≤step.L)(hK:4*step.L≤K)
    (hLift:∀u:I,(canonicalRoute (T.lift u)).length≤K)
    (hPair:∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K)
    (hP:2*(2*step.L+2*K+2)+2<N.val)(hPC:2*D+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (hMask:∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1)
    (h:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R A)
    (hf:((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤R)
    (hn:((D+6:ℕ):ℝ)≤R):
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) W
    let gf:=fun x:RawSite N.val=>g (physicalParent (m:=M.val) step.L x)
    let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step D K A
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf U e)≤δ) ∧
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf Ubar e)≤δ) ∧
    (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 g W e)≤δ):=by
  dsimp only
  have hLK:step.L≤K:=by omega
  obtain ⟨hF,hN⟩:=actualOldNativeUnaffectedComparisonBallCaps432 S step row v U Ubar W Q cut
    hNM q R A hA D K h hf hn
  obtain ⟨hComp,_⟩:=actualOldNativeUnaffectedRawPlaquetteCompare432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn U Ubar W a b hδQ S row v cut q D K R A hA
    hL2 hLK hLift hPair hRoot hP hSmall hPass h hf hn
  have hTree:=actualOldNativeRawLocalTreeMaskReadsOne432 step.L step.hL hNM tag U hMask
  let B:=actualOldNativeOriginalWeakComparisonQCap432 step K A
  let Δ:=actualOldNativeOriginalWeakComparisonDelta432 step K A
  have hB:0≤B:=by dsimp [B,actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432];positivity
  have hΔ:0≤Δ:=by dsimp [Δ,actualOldNativeOriginalWeakComparisonDelta432,actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432];positivity
  have hRel:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      actualOldNativeRelativeChord432 (U e) (Ubar e)≤Δ:=by
    intro e he
    have he':nativeSupDist (toNativeSite q) (nativeCenteredParent (m:=M.val) step.L e.1)≤D:=by
      simpa [actualOldFineParentWeakSet432] using he
    have hh:toNativeSite (physicalParent (m:=M.val) step.L e.1)=nativeCenteredParent step.L e.1:=by
      funext i
      exact fromNativeSiteCoord _ i
    have hp:nativeSupDist (toNativeSite q) (toNativeSite (physicalParent (m:=M.val) step.L e.1))≤D:=by
      rw [hh]; exact he'
    have hFN:=hF (physicalParent (m:=M.val) step.L e.1) (by omega)
    have hNN:=hN (physicalParent (m:=M.val) step.L e.1,e.2) (by simpa using (show
      nativeSupDist (toNativeSite q) (toNativeSite (physicalParent (m:=M.val) step.L e.1))≤D+6 by omega))
    have hh:=actualOldNativeTreeRelativeFromFinePlaquettes432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn hδQ U W tag a b e K A A
      hA hA hK hL2 hP hSmall hPass hTree hFN hLift hPair hRoot (fun _=>hNN)
    exact hh
  exact actualOldNativeCommonFrameThreeWeakBallsFromRawComparison432 step hNM q D hPC U W Q B A hB hA
    Δ (actualOldNativeOriginalWeakComparisonFinalCap432 step D K A) hΔ (le_refl _) hN hComp hRel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedThreeWeakBalls432
