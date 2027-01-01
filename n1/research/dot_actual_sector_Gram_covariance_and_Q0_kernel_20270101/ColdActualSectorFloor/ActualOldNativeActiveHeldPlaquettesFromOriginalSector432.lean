import ActualOldNativeActiveCenterUnaffectedSector432
import ActualOldNativeAllChannelCanonicalFloorFromHeldPlaquettes432
import ActualOldNativeUnaffectedRawPlaquetteCompare432
import ActualOldNativeRawComparisonThreshold432
import ActualOldNativeHeldBallPlaquettesFromRawComparison432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option quotPrecheck false
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (row:ActualOrdinaryRowConstants)
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ
variable (P:ℕ)
local notation "B"=>5*step.L+12*P
local notation "R"=>60*B+20
local notation "K"=>step.L+8*P

theorem actualOldNativeActiveHeldPlaquettesFromOriginalSector432
    {N M:ℕ+}[NeZero N.val][NeZero M.val](hNM:N.val=step.L*M.val)
    (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (hLift:∀i k,|(T idH).lift i k|≤(P:ℤ))(hL2:2≤step.L)(hFinePeriod:2*(2*step.L+2*K+2)+2<N.val)
    {TagA TagB Flag:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB][Fintype Flag][DecidableEq Flag]
    (axialDecode:Site M.val→TagA→I×FrameOrder)
    (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
    (δF δQ Cn:ℝ)(V:Config M.val)(a:Site M.val→TagA)(β:Link M.val→TagB)(hQs:δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
    (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
    (r:ℝ)(tag:Site M.val→FrameOrder)(U:Config N.val)
    (χ:ℝ→ℝ)(aF aN aLarge:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤aLarge)(hAN:2*aN≤aLarge)(hχ:∀z,4≤z→χ z=0)
    (hSmall:3*((K:ℕ):ℝ)*actualOldNativeRawFineComparisonChordCap432 step K aLarge<1)
    (hPass:3*((K:ℕ):ℝ)*actualOldNativeRawFineComparisonChordCap432 step K aLarge<δF):
      let Ubar:=centeredReplica (n:=N.val) step.L V
      let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
      let Q:=rawPredictor432 G U a β hQs
      let S:=actualOldDiagonalHistory432 steps
      let X:=registeredOrdinaryInput S step row v U Ubar V Q cut
      let sites:=generatedSeedSites X step.L flag Sf Sn Bad
      let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
      let Win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
      actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0→
      ((R+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r→
      ((R+6:ℕ):ℝ)≤10*r→
      ∀i∈Win.active,∀x:Site M.val,
        XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (nativeCenteredParent (m:=M.val) step.L i.1.1)
          (toNativeSite x)≤R+2→∀μ ν:Fin 4,chord (plaquetteGroup V x μ ν)≤
          4*(actualOldNativeOriginalWeakComparisonQCap432 step K aLarge+aLarge):=by
  classical
  dsimp only
  intro hSector hf hn i hi x hx μ ν
  let Ubar:=centeredReplica (n:=N.val) step.L V
  let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
  let Q:=rawPredictor432 G U a β hQs
  let S:=actualOldDiagonalHistory432 steps
  let X:=registeredOrdinaryInput S step row v U Ubar V Q cut
  let sites:=generatedSeedSites X step.L flag Sf Sn Bad
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  have ha:0≤aLarge:=by linarith
  obtain ⟨hLK,hPair,hRoot⟩:=actualOldNativeSharedLiftWeakPathCap432 (T idH) P hLift
  have hCan:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K:=by
    intro u
    rw [←actualOldOrderedLiftRouteLenEq432 (Equiv.refl _) _]
    exact hRoot u _
  let q:=physicalParent (m:=M.val) step.L i.1.1
  have hq:toNativeSite q=nativeCenteredParent (m:=M.val) step.L i.1.1:=by
    funext k
    exact fromNativeSiteCoord _ k
  have hUnaffected:actualOldNativeUnaffectedAnchor432 S step row v U Ubar V Q cut q (10*r) aLarge:=
    actualOldNativeActiveCenterUnaffectedSector432 (N:=N) (M:=M) (step:=step) V S row v U Q cut flag Sf Sn Bad r tree i hi
    χ aF aN aLarge (10*r) haF haN hAF hAN hχ hSector (le_refl _)
  obtain ⟨hComp,hNoise⟩:=actualOldNativeUnaffectedRawPlaquetteCompare432 (N:=N) (M:=M) (step:=step) (hNM:=hNM)
    (T idH) axialDecode member decode δF δQ Cn U Ubar V a β hQs S row v cut q R K (10*r) aLarge ha
    hL2 hLK hCan hPair hRoot hFinePeriod hSmall hPass hUnaffected hf hn
  have hCap:0≤actualOldNativeOriginalWeakComparisonQCap432 step K aLarge:=by
    unfold actualOldNativeOriginalWeakComparisonQCap432 actualOldNativeRawFineComparisonChordCap432
    positivity
  exact actualOldNativeHeldBallPlaquettesFromRawComparison432 V Q q R
    (actualOldNativeOriginalWeakComparisonQCap432 step K aLarge) aLarge hCap ha hNoise hComp x
    (by rw [hq];omega) μ ν
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveHeldPlaquettesFromOriginalSector432
