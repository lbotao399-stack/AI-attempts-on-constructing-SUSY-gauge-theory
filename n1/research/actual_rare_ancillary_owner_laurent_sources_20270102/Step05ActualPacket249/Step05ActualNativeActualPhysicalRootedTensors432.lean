import Step05ActualNativeTensorRootSum432
import Step05ActualNativeFineJointTensorEmbed432
import Step05ActualNativeSignedAveragedTensor432
import Step05ActualNativeFineChannelTensorPolynomial432
import Step05ActualNativeFineQuarticChannelTensorPolynomial432
import Step05ActualNativePriorLeadingPolynomial432
import Step05ActualNativePriorQuarticPolynomial432
import Step05ActualNativeActualNoiseCoeffPolynomial432

/-! The actual original local ordered cubic/quartic root populations:
direct fine F/E signed roots, inherited C3 and C4 signed roots with
their OWN original center zero, and real compact centered bond roots.
Fine roots use the actual step's centered cell convention. The same
joint fine/frame/coarse input and physical noise tensor are used. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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

local notation "X" => RawTopActualJointAllInput432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ



local notation "H"=>RawTopOrdinarySignedChannel432
local notation "R"=>H×Site N.val
local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))
def rawTopNativeActualFinePriorCubicTensor432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432):(R⊕R)→(Fin 3→W)→ℝ:=
  rawTopNativeTensorRootSum432
    (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M)
      (rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP3RootTensor432 steps row) cut cent))
    (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M)
      (rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) old3) cut 0))

def rawTopNativeActualFinePriorQuarticTensor432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432):(R⊕(R⊕R))→(Fin 4→W)→ℝ:=
  rawTopNativeTensorRootSum432
    (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M)
      (rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP4RootTensor432 steps row) cut cent))
    (rawTopNativeTensorRootSum432
      (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M)
        (rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) old3) cut 0))
      (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M)
        (rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) old4) cut 0)))

def rawTopNativeActualPhysicalRootedCubicTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432):
    ((R⊕R)⊕Link M.val)→(Fin 3→W)→ℝ:=
  rawTopNativeTensorRootSum432 (rawTopNativeActualFinePriorCubicTensor432 (N:=N) (M:=M) (step:=step) steps row cut old3)
    (fun e q=>(step.κ/2)*rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e 3 q)

def rawTopNativeActualPhysicalRootedQuarticTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432):
    ((R⊕(R⊕R))⊕Link M.val)→(Fin 4→W)→ℝ:=
  rawTopNativeTensorRootSum432 (rawTopNativeActualFinePriorQuarticTensor432 (N:=N) (M:=M) (step:=step) steps row cut old3 old4)
    (fun e q=>(step.κ/2)*rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e 4 q)

end
end Step17Source.Occupied.Marked
