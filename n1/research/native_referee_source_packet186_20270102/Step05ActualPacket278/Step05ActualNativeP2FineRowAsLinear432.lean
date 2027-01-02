import Step05ActualNativeSignedLinearBasisLiftRead432
import Step05ActualNativeLinearPolarRow432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeAdditiveAxialCurl851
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
local instance actualp2readfentryMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualP2FineFRowAsLinear432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (h:RawTopOrdinarySignedChannel432)(e:RawTopNativeFineFaceColor432 N)(p:RawTopOriginalJointTangent432 N M):
    rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        steps row cut hcap (.inl (h,e,false)) p=
    Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      rawTopNativeFineLinearF432 N e (rawTopOrdinarySignedPotential432 N cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) h
        (rawTopOriginalJointFine432 N M (Pi.single p 1))):=rfl
theorem rawTopNativeActualP2FineERowAsLinear432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (h:RawTopOrdinarySignedChannel432)(e:RawTopNativeFineFaceColor432 N)(p:RawTopOriginalJointTangent432 N M):
    rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        steps row cut hcap (.inl (h,e,true)) p=
    Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      rawTopNativeFineLinearE432 N steps row e (hcap e.2.1) (rawTopOrdinarySignedPotential432 N cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) h
        (rawTopOriginalJointFine432 N M (Pi.single p 1))):=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2FineFRowAsLinear432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2FineERowAsLinear432
