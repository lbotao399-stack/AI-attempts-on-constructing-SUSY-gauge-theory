import Step05ActualNativeActualFineBasisFrameResponse432
import Step05ActualNativeRectangleParentMember432
import Step05ActualNativeGaugeLiftedCell432

/-! Actual X0 row parent and member at the fixed centered physical residue use the true original chosen member of the registered patch, not a separate selector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance gaugeCellMemberDecEq:DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualCenteredCellLabelCount851
theorem rawTopNativeGaugeCellParent432(y0:LiftVector)(r:MidResidue step.L)(c:Fin 3):
    let E:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM)
    let q:=E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0),r,c)
    rawTopOriginalJointParent432 N M step q.1=rawTopNativePeriodizeLiftSite432 (n:=M.val) y0:=by
  intro E q
  rw [rawTopNativeJointParentEq432]
  have h:=rawTopNativeGaugeCellAnchor432 (hNM:=hNM) q
  rw [show E q=(toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0),r,c) from E.apply_symm_apply _] at h
  change nativeCenteredParent (m:=M.val) step.L q.1=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) at h
  change XuGap.ActualReplicaPlaquette851.fromNativeSite (nativeCenteredParent (m:=M.val) step.L q.1)=_
  rw [h]
  change (actualOldNativeSiteEquiv432 M).symm ((actualOldNativeSiteEquiv432 M) (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0))=_
  exact Equiv.symm_apply_apply _ _

theorem rawTopNativeActualGaugeCellMember432(y0:LiftVector)(r:MidResidue step.L)(c:Fin 3)
    (i:I)(hi:T.lift i=actualCenteredMidResidue step.L r)
    (hParent:∀x:Site N.val,∃!j:I,(G).site (rawTopOriginalJointParent432 N M step x) j=x):
    let E:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM)
    let q:=E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0),r,c)
    rawTopOriginalJointMember432 N M G step q.1=i:=by
  intro E q
  have hy:=rawTopNativeGaugeCellParent432 (hNM:=hNM) y0 r c
  change rawTopOriginalJointParent432 N M step q.1=_ at hy
  have hx:=rawTopNativeGaugeLiftedCell432 (hNM:=hNM) y0 r c
  change q=rawTopNativeLiftedGaugeSlot432 N (rawTopNativeGaugeLiftedCellCoord432 step.L y0 r) c at hx
  have hsite:(G).site (rawTopOriginalJointParent432 N M step q.1) i=q.1:=by
    rw [hy,hx]
    change endSigned (fineCenter step.L step.hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0))
      (canonicalRoute (T.lift i))=rawTopNativePeriodizeLiftSite432 (n:=N.val) (rawTopNativeGaugeLiftedCellCoord432 step.L y0 r)
    rw [rawTopNativeFineCenterLifted432 (hNM:=hNM),hi]
    apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
    intro k
    change actualOldNativeCoord432 (endSigned _ _) k=actualOldNativeCoord432 _ k
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
    have hc(z:LiftVector):actualOldNativeCoord432 (rawTopNativePeriodizeLiftSite432 (n:=N.val) z) k=(z k:ZMod N.val):=
      congrFun (rawTopNativeLiftedNativeCoord432 (n:=N.val) z) k
    rw [hc,hc]
    simp [rawTopNativeGaugeLiftedCellCoord432]
  obtain ⟨j,hj,huniq⟩:=hParent q.1
  exact (huniq _ (rawTopOriginalJointMember_eq432 N M G step q.1 (hParent q.1))).trans (huniq _ hsite).symm
theorem rawTopNativeActualCenterSampleMember432
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (y:Site M.val)(d:Fin step.J→(Fin 4→Fin step.L)):
    rawTopOriginalCenterSample432 G y d=T.member d:=by
  unfold rawTopOriginalCenterSample432
  exact hMember (y,0) d

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCellParent432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGaugeCellMember432

#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCenterSampleMember432
