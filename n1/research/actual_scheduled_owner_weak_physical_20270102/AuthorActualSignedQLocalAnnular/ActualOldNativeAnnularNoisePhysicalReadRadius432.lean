import ActualOldNativeAnnularNoiseAffineRestriction432
import ActualOldNativeSignedDQCoarseReadBall432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
attribute [local instance] Classical.propDecidable
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" h => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn


local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (V W:Config M.val)(h:H)(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
local notation "old"=>actualOldNativeAffineSignedStoredInv432 h q.1
local notation "Us" W=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h
local notation "D" W=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T W h e
local notation "R"=>actualFirstProtectedCompleteMidReads432 (D V).rootL (D V).rootR (D V).lift step.L step.J (D V).axis
variable (a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)

/-- The whole actual successful raw predictor AND its complete
protected one-hot DQ read support lie in the same physical coarse
ball. This is the actual local read roster used in the owner arc. -/
theorem actualOldNativeAnnularNoisePhysicalReadRadius432
    (V:Config M.val)(h:H)(e:Link M.val)(P0 D0:ℕ)
    (hLift:∀i k,|(T h).lift i k|≤(P0:ℤ))
    (hD:((5*step.L+12*P0:ℕ):ℝ)/(step.L:ℝ)+2≤(D0:ℝ))
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (f:Link N.val)(hf:f∈actualOldNativeAnnularPhysicalReadSet432 h
      (actualOldNativeAnnularNoiseReadSet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn V h e)):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (nativeCenteredParent (m:=M.val) step.L f.1)≤(D0:ℝ):=by
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  have hgood:g∈actualOldNativeRawGoodBondReads432 (G h) e:=by
    rcases Finset.mem_union.mp hg with hg1|hg2
    · exact hg1
    · exact actualOldNativeCompleteProtectedDQInGoodRawReads432 (hNM:=hNM) T axialDecode member decode
        δF δQ Cn V h e hm g hg2
  have hh:=actualOldNativeSignedRawGoodBondReadBall432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn h e P0 D0 hLift hD g hgood
  change (nativeSupDist _ _:ℝ)≤(D0:ℝ)
  have hn:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h g).1)≤D0:=by
    simpa [actualOldFineParentWeakSet432] using hh
  exact_mod_cast hn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoisePhysicalReadRadius432
