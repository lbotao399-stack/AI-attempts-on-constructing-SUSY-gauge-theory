import ActualOldNativeOwnerSignedOuterCard432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851 XuGap.ActualNativeSelectorCut851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualAffectedNativeCoarseSource851
open XuGap.ActualSeedOwnerCardinality851 XuGap.ActualSelectedEnergyRoster851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualCompulsoryOwnerFinal851
open XuGap.ActualInnerUnionReserve851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102OuterCardPrice : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102OuterCardPrice : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102OuterCardPrice : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102OuterCardPrice : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (r:ℝ)

/-- One fixed stage C_L for each of the three literal annular raw row
rosters. The 500r owner count is the same original seed roster once. -/
theorem actualOldNativeOwnerSignedOuterCardPrice432
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)(h:H):
    let own:=outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
    let Af:=rawOwned own (actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L h)
    let Ab:=rawOwned own (actualOldNativeOwnerNoiseAnchor432 (M:=M) h)
    let Ac:=rawOwned own (actualOldNativeOwnerCoarseAnchor432 (M:=M) h)
    let C:=max (6*(step.L:ℝ)^4*405^4) (256*203^4)
    0≤C ∧
    (Af.card:ℝ)≤C*(1+r)^4*(nativeOwnerCount sites0 r o:ℝ) ∧
    (Ab.card:ℝ)≤C*(1+r)^4*(nativeOwnerCount sites0 r o:ℝ) ∧
    (Ac.card:ℝ)≤C*(1+r)^4*(nativeOwnerCount sites0 r o:ℝ):=by
  intro own Af Ab Ac C
  let R:=⌊200*r+2⌋₊
  let n:=nativeOwnerCount sites0 r o
  obtain ⟨hf,hb,hc⟩:=actualOldNativeOwnerSignedOuterCard432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 r hSites o hr h
  have hR:(R:ℝ)≤200*r+2:=Nat.floor_le (by linarith)
  have hR':2*(R:ℝ)+1≤405*(1+r):=by linarith
  have hM:1+(200*r+2)≤203*(1+r):=by linarith
  have hhf:(Af.card:ℝ)≤6*(step.L:ℝ)^4*(2*(R:ℝ)+1)^4*(n:ℝ):=by
    exact_mod_cast hf
  have hC:0≤C:=by dsimp [C];positivity
  have hn:0≤(n:ℝ):=by positivity
  have hr1:0≤1+r:=by linarith
  refine ⟨hC,?_,?_,?_⟩
  · calc
      _≤6*(step.L:ℝ)^4*(405*(1+r))^4*(n:ℝ):=hhf.trans (by gcongr)
      _=(6*(step.L:ℝ)^4*405^4)*(1+r)^4*(n:ℝ):=by ring
      _≤_:=by gcongr;exact le_max_left _ _
  · calc
      _≤256*(203*(1+r))^4*(n:ℝ):=hb.trans (by gcongr)
      _=(256*203^4)*(1+r)^4*(n:ℝ):=by ring
      _≤_:=by gcongr;exact le_max_right _ _
  · calc
      _≤256*(203*(1+r))^4*(n:ℝ):=hc.trans (by gcongr)
      _=(256*203^4)*(1+r)^4*(n:ℝ):=by ring
      _≤_:=by gcongr;exact le_max_right _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedOuterCardPrice432
