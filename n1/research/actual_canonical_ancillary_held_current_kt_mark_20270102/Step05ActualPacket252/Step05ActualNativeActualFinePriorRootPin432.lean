import Step05ActualNativeActualPhysicalRootedTensors432
import Step05ActualNativeFineP3P4CompleteRootPin432
import Step05ActualNativePriorFineMetricRootPin432
import Step05ActualNativeSignedAverageFromFineRootPin432

/-! Actual direct fine and inherited signed root populations,
same actual centers and fine-slot inclusion, with before-period
root/pin price inherited from the literal old history bank. -/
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

open XuGap.ActualGeneratedSeedGeometry851
local instance rootedActualMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def rawTopNativeActualFinePriorCubicAnchor432(cut:RawTopOrdinaryCoordinate432 N):(R⊕R)→NativeSite M.val:=
  Sum.elim (rawTopNativeSignedAverageAnchor432 N M step.L cut cent) (rawTopNativeSignedAverageAnchor432 N M step.L cut 0)
def rawTopNativeActualFinePriorQuarticAnchor432(cut:RawTopOrdinaryCoordinate432 N):(R⊕(R⊕R))→NativeSite M.val:=
  Sum.elim (rawTopNativeSignedAverageAnchor432 N M step.L cut cent)
    (Sum.elim (rawTopNativeSignedAverageAnchor432 N M step.L cut 0) (rawTopNativeSignedAverageAnchor432 N M step.L cut 0))

def rawTopNativeActualFineCubicBudget432(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  let C:=rawTopNativeFineRowRootPinConst432 J κmin row
  (Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *(C*C)+C*C)
def rawTopNativeActualFineQuarticBudget432(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  let C:=rawTopNativeFineRowRootPinConst432 J κmin row
  let AA:=C*C+(|(1/2:ℝ)|)*(C*C)
  (Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *AA+(C*C)+|(1/2:ℝ)| *(C*C))+
        |row.cdfine/8| *((Fintype.card HistTwo:ℝ)*3*3*((C*C)*(C*C)))

include hNM
theorem rawTopNativeActualFinePriorCubicRootPin432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(u:ℝ)(hu:0<u)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (ρ:ℝ)(hρ:0≤ρ)(hR:4*ρ≤(actualOldHistUniformContourWidth432 J κmin row/4)/16)
    (hU:4*ρ≤rawTopNativeJetAbsorbRate432 u 1):
    rawTopNativeRootPinBound432 (rawTopNativeActualFinePriorCubicAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      (rawTopNativeActualFinePriorCubicTensor432 (N:=N) (M:=M) (step:=step) steps row cut old3)
      ((Real.exp ρ)^3*(rawTopNativeActualFineCubicBudget432 J κmin row)+
        (Real.exp ρ)^3*rawTopNativePriorC3LeadingBudget432 u old3):=by
  let F:=rawTopNativeFineP3RootTensor432 (n:=N.val) steps row
  let P:=rawTopNativeActualC3PriorLeadingTensor432 (N:=N) old3
  let BF:=rawTopNativeActualFineCubicBudget432 J κmin row
  let BP:=rawTopNativePriorC3LeadingBudget432 u old3
  have hF:=rawTopNativeSignedAverageFromFineRootPin432 N M step.L hNM ρ _ hρ hR cut cent F BF
    (rawTopNativeFineP3CompleteRootPin432 N J steps hA hJ κmin hmin hκ row hRow)
  have hP:=rawTopNativeSignedAverageFromFineRootPin432 N M step.L hNM ρ _ hρ hU cut 0 P BP
    (rawTopNativePriorFineMetricC3LeadingRootPin432 N u hu old3 hOld3)
  exact rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _
    (rawTopNativeFineJointTensorRootPin432 N M step.L _ ρ _ _ hF)
    (rawTopNativeFineJointTensorRootPin432 N M step.L _ ρ _ _ hP)

theorem rawTopNativeActualFinePriorQuarticRootPin432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (ρ:ℝ)(hρ:0≤ρ)(hR:4*ρ≤(actualOldHistUniformContourWidth432 J κmin row/4)/16)
    (hU3:4*ρ≤rawTopNativeJetAbsorbRate432 u 2)(hU4:4*ρ≤rawTopNativeJetAbsorbRate432 u 1):
    rawTopNativeRootPinBound432 (rawTopNativeActualFinePriorQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      (rawTopNativeActualFinePriorQuarticTensor432 (N:=N) (M:=M) (step:=step) steps row cut old3 old4)
      ((Real.exp ρ)^4*rawTopNativeActualFineQuarticBudget432 J κmin row+
        ((Real.exp ρ)^4*rawTopNativePriorC3QuarticBudget432 u old3+(Real.exp ρ)^4*rawTopNativePriorC4LeadingBudget432 u old4)):=by
  let F:=rawTopNativeFineP4RootTensor432 (n:=N.val) steps row
  let P:=rawTopNativeActualC3PriorQuarticTensor432 (N:=N) old3
  let Q:=rawTopNativeActualC4PriorLeadingTensor432 (N:=N) old4
  let BF:=rawTopNativeActualFineQuarticBudget432 J κmin row
  let BP:=rawTopNativePriorC3QuarticBudget432 u old3
  let BQ:=rawTopNativePriorC4LeadingBudget432 u old4
  have hF:=rawTopNativeSignedAverageFromFineRootPin432 N M step.L hNM ρ _ hρ hR cut cent F BF
    (rawTopNativeFineP4CompleteRootPin432 N J steps hA hJ κmin hmin hκ row hRow)
  have hP:=rawTopNativeSignedAverageFromFineRootPin432 N M step.L hNM ρ _ hρ hU3 cut 0 P BP
    (rawTopNativePriorFineMetricC3QuarticRootPin432 N u hu old3 hOld3)
  have hQ:=rawTopNativeSignedAverageFromFineRootPin432 N M step.L hNM ρ _ hρ hU4 cut 0 Q BQ
    (rawTopNativePriorFineMetricC4LeadingRootPin432 N u hu old4 hOld4)
  exact rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _
    (rawTopNativeFineJointTensorRootPin432 N M step.L _ ρ _ _ hF)
    (rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _
      (rawTopNativeFineJointTensorRootPin432 N M step.L _ ρ _ _ hP)
      (rawTopNativeFineJointTensorRootPin432 N M step.L _ ρ _ _ hQ))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFinePriorCubicRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFinePriorQuarticRootPin432
