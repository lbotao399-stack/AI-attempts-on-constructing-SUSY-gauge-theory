import ActualInnerChosenImageWitness432
import ActualOldNativeSignedFlagIncidenceOwnSameSites432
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
local instance rootSeedChosenFlagSameN20270102 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedChosenFlagSameM20270102 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedChosenFlagSameMetric20270102 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(Ubar:Config N.val)(V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Bad:Finset (NativeSite M.val))
local notation "Seed"=>actualChosenSeeds Sf Sn Bad



variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))

theorem actualOldNativeInnerChosenFlagIncidenceSameSites432(hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)(hSites:sites0=generatedSeedSites Xbar step.L (id:NativeSite M.val→NativeSite M.val) Sf Sn Bad)(r:ℝ)(hr:1≤r)
  (A:ActualInnerComponent sites0 r)(h:ActualOldNativeAffineChannel432)
  (x:NativeSite M.val)
  (hx:x∈(actualInnerChosenImage432 Sf Sn Bad sites0 r A).toRight.toRight):
  ∃q:RegisteredFace M.val,
    q∈rawOwned (actualInnerMask sites0 r A) (actualOldNativeOwnerCoarseAnchor432 h) ∧
    x∈actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q) ∧
    v.tc<chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)) := by
  classical
  obtain ⟨s0,hsA,hval⟩:=actualInnerChosenFlagWitness432 Sf Sn Bad sites0 r A x hx
  have hxBad:x∈Bad:=by
    have hp:=s0.property
    change s0.val∈actualChosenSeeds Sf Sn Bad at hp
    rw [hval] at hp
    simpa [actualChosenSeeds] using hp
  have hxS:x∈sites0 s0:=by
    rw [hSites]
    change x∈generatedSeedSites Xbar step.L id Sf Sn Bad s0
    unfold generatedSeedSites
    rw [hval]
    simp
  have hxA:actualInnerMask sites0 r A x=true:=(actualInnerMaskMem sites0 r A x).mpr
    ⟨s0,hsA,x,hxS,by rw [dist_self];linarith⟩
  obtain ⟨q,hq,hstrong,hinc,_⟩:=actualOldNativeSignedFlagIncidenceOwnSameSites432 S step row v Ubar V Qbar cut Sf Sn Bad sites0 hBadEq hSites r hr A h x hxBad hxA
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,hinc,hstrong⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInnerChosenFlagIncidenceSameSites432
