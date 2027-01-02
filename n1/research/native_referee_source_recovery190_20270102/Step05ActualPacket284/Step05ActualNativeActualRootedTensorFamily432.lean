import Step05ActualNativeActualNoiseOrderedTensorCanonicalCauchy432
import Step05ActualNativeActualFinePriorZeroExtendLimits432
import Step05ActualNativeActualNoiseTensorPoint432
import Step05ActualNativeJointAllNumberedRead432
import Step05ActualNativeNoisePairDescriptorBound432
import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeActualNoiseTensorSemantic432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators ContDiff Topology Matrix.Norms.L2Operator
open Filter
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance rootActualFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance rootActualFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance rootActualFamDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)
abbrev RawTopNativeFineRootExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=RawTopOrdinarySignedChannel432×Site (rawTopNativeExpandFine432 step n).val
abbrev RawTopNativeCubicRootExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=
  ((RawTopNativeFineRootExpand432 step n⊕RawTopNativeFineRootExpand432 step n)⊕Link (rawTopNativeExpandCoarse432 n).val)
abbrev RawTopNativeQuarticRootExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=
  ((RawTopNativeFineRootExpand432 step n⊕(RawTopNativeFineRootExpand432 step n⊕RawTopNativeFineRootExpand432 step n))⊕Link (rawTopNativeExpandCoarse432 n).val)
abbrev RawTopNativeFineLiftedRoot432:=RawTopOrdinarySignedChannel432×LiftVector
abbrev RawTopNativeCubicLiftedRoot432:=((RawTopNativeFineLiftedRoot432⊕RawTopNativeFineLiftedRoot432)⊕(LiftVector×Fin 4))
abbrev RawTopNativeQuarticLiftedRoot432:=((RawTopNativeFineLiftedRoot432⊕(RawTopNativeFineLiftedRoot432⊕RawTopNativeFineLiftedRoot432))⊕(LiftVector×Fin 4))
def rawTopNativeFineRootPeriodize432(n:ℕ)(r:RawTopNativeFineLiftedRoot432):RawTopNativeFineRootExpand432 step n:=(r.1,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) r.2)
def rawTopNativeNoiseRootPeriodize432(n:ℕ)(r:LiftVector×Fin 4):Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) r.1,r.2)
def rawTopNativeCubicRootPeriodize432(n:ℕ):RawTopNativeCubicLiftedRoot432→RawTopNativeCubicRootExpand432 step n:=
  Sum.map (Sum.map (rawTopNativeFineRootPeriodize432 step n) (rawTopNativeFineRootPeriodize432 step n)) (rawTopNativeNoiseRootPeriodize432 n)
def rawTopNativeQuarticRootPeriodize432(n:ℕ):RawTopNativeQuarticLiftedRoot432→RawTopNativeQuarticRootExpand432 step n:=
  Sum.map (Sum.map (rawTopNativeFineRootPeriodize432 step n) (Sum.map (rawTopNativeFineRootPeriodize432 step n) (rawTopNativeFineRootPeriodize432 step n))) (rawTopNativeNoiseRootPeriodize432 n)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)(old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
def rawTopNativeActualCubicRootExpansion432(n:ℕ):RawTopNativeCubicRootExpand432 step n→(Fin 3→RawTopNativeJointAllSlot432 (NF n) (MC n))→ℝ:=
  rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ steps row (rawTopNativeP2ExpansionCut432 step cut n) old3

def rawTopNativeActualQuarticRootExpansion432(n:ℕ):RawTopNativeQuarticRootExpand432 step n→(Fin 4→RawTopNativeJointAllSlot432 (NF n) (MC n))→ℝ:=
  rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ steps row (rawTopNativeP2ExpansionCut432 step cut n) old3 old4
end Step17Source.Occupied.Marked
