import ActualOldNativeAnnularCoarseGood432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeH200NearSeedInner432
import ActualOldNativeAllChannelHeldEnergyBank432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualInnerUnionReserve851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualSelectedEnergyRoster851 XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7CoarseRebindN20270102 : NeZero N.val:=⟨N.ne_zero⟩
local instance b7CoarseRebindM20270102 : NeZero M.val:=⟨M.ne_zero⟩
local instance b7CoarseRebindMetric20270102 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(Ubar:Config N.val)(V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
local notation "Bad0"=>actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut
local notation "sites1"=>generatedSeedSites Xbar step.L id Sf Sn Bad0
local notation "Seed"=>actualChosenSeeds Sf Sn Bad0
theorem actualOldNativeAnnularCoarseGoodSameSites432
    (Bad:Finset (NativeSite M.val))(hBad:Bad=Bad0)
    (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (r:ℝ)(hr:0≤r)(o:originalFullSeedComponent851 sites0 r)
    (h:ActualOldNativeAffineChannel432)(q:RegisteredFace M.val)
    (ho:outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
      (actualOldNativeOwnerCoarseAnchor432 h q)=true):
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤v.tc:=by
  subst Bad
  subst sites0
  exact actualOldNativeAnnularCoarseGood432 S step row v Ubar V Qbar cut Sf Sn r hr o h q ho
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularCoarseGoodSameSites432
