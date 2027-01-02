import ActualOldNativeStationaryTreeJointAction432
import Step05ActualNativeJointGaugeOrbitPacking432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p534NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p534MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p534NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local notation "V" => actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
def actualOldNativeStationaryJointFine432(v:Y):Config N.val:=V (fun p=>v (.inl p))
def actualOldNativeStationaryJointFrame432(v:Y)(y:Site M.val):SU2:=actualFrameExpGroup (fun c=>v (.inr (y,c)))
def actualOldNativeStationaryJointRoot432(rad:ℝ)(v:Y)(y:Site M.val):SU2:=actualOldNativeStationaryJointFrame432 v y*rawTopOriginalCenter432 G rad (actualOldNativeStationaryJointFine432 v) y
def actualOldNativeStationaryJointTreeGauge432(rad:ℝ)(tag:Site M.val→FrameOrder)(v:Y):Site N.val→SU2:= actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag (actualOldNativeStationaryJointFine432 v) (actualOldNativeStationaryJointRoot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad v)
def actualOldNativeStationaryJointTreeField432(rad:ℝ)(tag:Site M.val→FrameOrder)(v:Y):Config N.val:=actualOldLocalGaugeField432 (actualOldNativeStationaryJointTreeGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag v) (actualOldNativeStationaryJointFine432 v)
def actualOldNativeStationaryCoarseField432(B:RawTopPhysicalPotential432 M.val):Config M.val:=fun e=>actualFrameExpGroup (B e)

theorem actualOldNativeStationaryJointTreeChartAction432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hq:(G).δQ≤1)(hd:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(tag:Site M.val→FrameOrder)(v:Y)(B:RawTopPhysicalPotential432 M.val):
 actualOldNativeStationaryRawAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn steps row cut a b hq (actualOldNativeStationaryJointTreeField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag v) (actualOldNativeStationaryCoarseField432 B) =
 rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hq steps row cut (rawTopNativePackJoint432 (N:=N) (M:=M) v B):=by
  let U:=actualOldNativeStationaryJointFine432 v
  let Φ:=actualOldNativeStationaryJointFrame432 v
  let W:=actualOldNativeStationaryCoarseField432 B
  let g:=actualOldNativeStationaryJointTreeGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag v
  have hRoot (y:Site M.val):g (fineCenter step.L step.hL hNM y)=Φ y*rawTopOriginalCenter432 G rad U y:=by
    unfold g actualOldNativeStationaryJointTreeGauge432
    rw [actualOldNativeStationaryTreeFrameCenter432]
    rfl
  change actualOldNativeStationaryRawAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn steps row cut a b hq (actualOldLocalGaugeField432 g U) W=_
  rw [actualOldNativeStationaryGroupJointAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn steps row cut rad a b hq hd hF hcap g U Φ W hRoot]
  unfold rawTopNativeJointFineNoiseAction432 rawTopNativeJointNoiseField432
  rw [rawTopNativeFineExtractPhysicalRead432]
  rfl

theorem actualOldNativeStationaryJointTreeChartMask432(rad:ℝ)(tag:Site M.val→FrameOrder)(v:Y)(e:Link N.val)
 (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true):
  actualOldNativeStationaryJointTreeField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag v e=1:=by
  unfold actualOldNativeStationaryJointTreeField432 actualOldNativeStationaryJointTreeGauge432
  exact actualOldNativeStationaryTreeFrameMask432 tag _ _ e he
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryJointTreeChartAction432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryJointTreeChartMask432
