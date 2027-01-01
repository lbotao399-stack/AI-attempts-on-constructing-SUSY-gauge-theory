import ActualOldNativeActiveHeldPlaquettesFromOriginalSector432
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
set_option maxHeartbeats 3000000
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

theorem actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
    (δF δQ:ℝ)(hcd:0<cd)(hκ:0<κ)(hL2:2≤step.L)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      (∀i k,|(T idH).lift i k|≤(P:ℤ))→2*B+1<N.val→2*R+2<M.val→2*(2*step.L+2*K+2)+2<N.val→
      ∀(TagA TagB Flag:Type)[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB][Fintype Flag][DecidableEq Flag],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(a:Site M.val→TagA)(β:Link M.val→TagB)
      (steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
      (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
      (r:ℝ)(tag:Site M.val→FrameOrder)(U:Config N.val)
      (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
      (χ:ℝ→ℝ)(aF aN aLarge:ℝ),
      0<aF→0<aN→2*aF≤aLarge→2*aN≤aLarge→aLarge<α0→(∀z,4≤z→χ z=0)→
      (∀e d,member e (decode e d)=(T idH).member d)→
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
      let A:=actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hQs steps row v cut sites r tag UF dchart cfrozen χfrozen
      (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 step.L B cd κ•
        (1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)).PosSemidef :=by
  classical
  obtain ⟨t0,ht0,hprop⟩:=actualOldNativeAllChannelCanonicalFloorFromHeldPlaquettes432
    (step:=step) (I:=I) row P δF δQ hcd hκ hF hFs hQ hQs
  obtain ⟨ε,hε,hεprop⟩:=actualOldNativeRawFineComparisonThreshold432 step K δF hF
  let C:ℝ:=4*(actualOldNativeOriginalWeakComparisonQCap432 step K 1+1)
  have hC:0<C:=by dsimp [C,actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432];positivity
  refine ⟨min ε (t0/C),lt_min hε (div_pos ht0 hC),?_⟩
  intro N M ninst minst hNM T hLift hPeriod hCoarsePeriod hFinePeriod TagA TagB Flag ia na da ib nb iFlag dFlag axialDecode member decode Cn V a β steps v cut flag Sf Sn Bad r tag U UF dchart cfrozen χfrozen χ aF aN aLarge haF haN hAF hAN hLarge hχ hmem
  dsimp only
  intro hSector hf hn
  let Ubar:=centeredReplica (n:=N.val) step.L V
  let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
  let Q:=rawPredictor432 G U a β hQs
  let S:=actualOldDiagonalHistory432 steps
  let X:=registeredOrdinaryInput S step row v U Ubar V Q cut
  let sites:=generatedSeedSites X step.L flag Sf Sn Bad
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  let t:=4*(actualOldNativeOriginalWeakComparisonQCap432 step K aLarge+aLarge)
  have ha:0≤aLarge:=by linarith
  have ht:0≤t:=by dsimp [t,actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432];positivity
  have ht' : t=C*aLarge:=by dsimp [t,C,actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432];ring
  have hsmall:t≤t0:=by
    rw [ht']
    have hh: aLarge*C≤t0:=(le_div_iff₀ hC).1 (hLarge.le.trans (min_le_right _ _))
    simpa [mul_comm] using hh
  obtain ⟨hSmall,hPass⟩:=hεprop aLarge ha (hLarge.trans_le (min_le_left _ _))
  apply hprop N M hNM T hLift hPeriod hCoarsePeriod TagA TagB _ axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen t ht hsmall hmem
  exact actualOldNativeActiveHeldPlaquettesFromOriginalSector432
    (step:=step) row P hNM T hLift hL2 hFinePeriod axialDecode member decode δF δQ Cn V a β hQs
    steps v cut flag Sf Sn Bad r tag U χ aF aN aLarge haF haN hAF hAN hχ hSmall hPass hSector hf hn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
