import Step05ActualNativeSampleMeanEnergy432
import Step05ActualNativeRtotGaugeCurve432
import Step05ActualNativeHarmonicMeanZero432
import Step05ActualNativeHarmonicMeanZero432
import ActualOldNativeCenteredForestCoordinateCore432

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
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ

theorem rawTopNativeFrameSampleInjective432(i:I):
    Function.Injective (fun y:Site M.val=>(G).site y i):=by
  intro y z h
  change endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i))=
      endSigned (fineCenter step.L step.hL hNM z) (canonicalRoute (T.lift i)) at h
  have he:fineCenter step.L step.hL hNM y=fineCenter step.L step.hL hNM z:=by
    apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
    intro k
    have hh:=congrArg (fun x=>actualOldNativeCoord432 x k) h
    rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432] at hh
    exact add_right_cancel hh
  apply congrArg (XuGap.ActualReplicaPlaquette851.physicalParent (m:=M.val) step.L) at he
  rw [fineCenterParent,fineCenterParent] at he
  exact he

theorem rawTopNativeGaugeAverageUniformEnergy432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d):
    (∑y:Site M.val,∑c:Fin 3,(rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c)^2)≤
      ∑x:RawTopOriginalGaugeSite432 N,(q x)^2:=by
  classical
  let D:=Fin step.J→(Fin 4→Fin step.L)
  have hm:∀y d,rawTopOriginalCenterSample432 G y d=T.member d:=by
    intro y d
    unfold rawTopOriginalCenterSample432
    exact hMember (y,0) d
  have hR:(∑x:RawTopOriginalGaugeSite432 N,(q x)^2)=∑x:Site N.val,∑c:Fin 3,(q (x,c))^2:=Fintype.sum_prod_type _
  rw [hR]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun y:Site M.val=>fun c:Fin 3=>(rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c)^2)]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun x:Site N.val=>fun c:Fin 3=>(q (x,c))^2)]
  apply Finset.sum_le_sum
  intro c _
  unfold rawTopNativeGaugeAverage432
  simp_rw [hm]
  exact rawTopNativeSampleMeanEnergy432
    (fun (d:D) (y:Site M.val)=>(G).site y (T.member d))
    (fun d=>rawTopNativeFrameSampleInjective432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (T.member d))
    (fun x:Site N.val=>q (x,c))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameSampleInjective432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeAverageUniformEnergy432
