import ActualOldNativeOutputBadClearance432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeH200NearSeedInner432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeMandatoryProfileAnchorDiameter432
import ActualOldNativeSignedFlagIncidenceOwn432
import ActualInnerChosenSeedCount432
import OriginalActualOwnerEnergyBinding851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualInnerUnionReserve851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualSelectedEnergyRoster851 XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedChosenFlagN20270102 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedChosenFlagM20270102 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedChosenFlagMetric20270102 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(Ubar:Config N.val)(V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
local notation "Bad"=>actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut
local notation "sites0"=>generatedSeedSites Xbar step.L id Sf Sn Bad
local notation "Seed"=>actualChosenSeeds Sf Sn Bad


local instance rootChosenFlagFaceDecEq : DecidableEq (RegisteredFace N.val):=Classical.decEq _
local instance rootChosenFlagBondDecEq : DecidableEq (RegisteredBond M.val):=Classical.decEq _
local instance rootChosenFlagSiteDecEq : DecidableEq (NativeSite M.val):=Classical.decEq _
local instance rootChosenFlagSumDecEq : DecidableEq (RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)):=inferInstance

theorem actualOldNativeInnerChosenFlagIncidence432(r:ℝ)(hr:1≤r)
  (A:ActualInnerComponent sites0 r)(h:ActualOldNativeAffineChannel432)
  (x:NativeSite M.val)
  (hx:x∈(actualInnerChosenImage432 Sf Sn Bad sites0 r A).toRight.toRight):
  ∃q:RegisteredFace M.val,
    q∈rawOwned (actualInnerMask sites0 r A) (actualOldNativeOwnerCoarseAnchor432 h) ∧
    x∈actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q) ∧
    v.tc<chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)) := by
  classical
  let E:=actualInnerChosenImage432 Sf Sn Bad sites0 r A
  have hxE:(Sum.inr (Sum.inr x):RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val))∈E:=
    Finset.mem_toRight.mp (Finset.mem_toRight.mp hx)
  obtain ⟨s0,hs,hval⟩:=Finset.mem_image.mp hxE
  have hsA:actualInnerOwner sites0 r s0=A:=(Finset.mem_filter.mp hs).2
  have hxBad:x∈Bad:=by
    have hp:=s0.property
    change s0.val∈actualChosenSeeds Sf Sn Bad at hp
    rw [hval] at hp
    simpa [actualChosenSeeds] using hp
  have hxS:x∈sites0 s0:=by
    change x∈generatedSeedSites Xbar step.L id Sf Sn Bad s0
    unfold generatedSeedSites
    rw [hval]
    simp
  have hxA:actualInnerMask sites0 r A x=true:=(actualInnerMaskMem sites0 r A x).mpr
    ⟨s0,hsA,x,hxS,by rw [dist_self];linarith⟩
  obtain ⟨q,hq,hstrong,hinc,_⟩:=actualOldNativeSignedFlagIncidenceOwn432 S step row v Ubar V Qbar cut Sf Sn r hr A h x hxBad hxA
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,hinc,hstrong⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInnerChosenFlagIncidence432
