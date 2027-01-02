import Step05ActualNativeActualNoiseRootPinComplete432
import Step05ActualNativeActualFinePriorRootPin432

/-! Complete original physical local P3/P4 root/pin masses: the
same actual direct fine, inherited C3/C4, and true selected compact
bond populations. All rates and prices are stage-fixed before
period; no independent local tensor callback. -/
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

open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix.Norms.L2Operator
local instance physicalRootMassMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)


def rawTopNativeActualPhysicalCubicAnchor432(cut:RawTopOrdinaryCoordinate432 N):((R⊕R)⊕Link M.val)→NativeSite M.val:=
  Sum.elim (rawTopNativeActualFinePriorCubicAnchor432 (N:=N) (M:=M) (step:=step) cut) (fun e=>toNativeSite e.1)
def rawTopNativeActualPhysicalQuarticAnchor432(cut:RawTopOrdinaryCoordinate432 N):((R⊕(R⊕R))⊕Link M.val)→NativeSite M.val:=
  Sum.elim (rawTopNativeActualFinePriorQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut) (fun e=>toNativeSite e.1)

theorem rawTopNativeActualPhysicalRootedP3P4Price432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (P:ℕ)(hLift:∀i j,|T.lift i j|≤(P:ℤ))(hL:step.L≤8*P)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let ρ:=min (η/64) (u/48)
    let D0:=rawTopNativeActualNoiseFactorConst432 (step:=step) ψ h0 hψ φ hφ*(1+P+step.L:ℝ)
    let B:=fun k:ℕ=>(rawTopNativeActualNoiseTraceConst432*D0)^k/(k.factorial:ℝ)
    let K3:=(Real.exp ρ)^3*(rawTopNativeActualFineCubicBudget432 J κmin row)+
        (Real.exp ρ)^3*rawTopNativePriorC3LeadingBudget432 u old3+
        rawTopNativeActualNoiseRootPinBudget432 (step:=step) P 3 ρ (B 3) step.κ
    let K4:=(Real.exp ρ)^4*rawTopNativeActualFineQuarticBudget432 J κmin row+
        ((Real.exp ρ)^4*rawTopNativePriorC3QuarticBudget432 u old3+(Real.exp ρ)^4*rawTopNativePriorC4LeadingBudget432 u old4)+
        rawTopNativeActualNoiseRootPinBudget432 (step:=step) P 4 ρ (B 4) step.κ
    0<ρ∧
    rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      (rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3) K3∧
    rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      (rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4) K4:=by
  intro η ρ D0 B K3 K4
  let a0:HistTwo:=⟨{0,1},by decide⟩
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a0 a0).1
  have hρ:0<ρ:=lt_min (by positivity) (by positivity)
  have hR:4*ρ≤η/16:=by have h:=min_le_left (η/64) (u/48);unfold ρ;linarith
  have hU3:4*ρ≤rawTopNativeJetAbsorbRate432 u 2:=by
    have h:=min_le_right (η/64) (u/48)
    unfold ρ rawTopNativeJetAbsorbRate432
    norm_num
    linarith
  have hU4:4*ρ≤rawTopNativeJetAbsorbRate432 u 1:=by
    have h:=min_le_right (η/64) (u/48)
    unfold ρ rawTopNativeJetAbsorbRate432
    norm_num
    linarith
  have h3:=rawTopNativeActualFinePriorCubicRootPin432 (hNM:=hNM) J steps hA hJ κmin hmin hκ row hRow cut old3 u hu hOld3 ρ hρ.le hR hU4
  have h4:=rawTopNativeActualFinePriorQuarticRootPin432 (hNM:=hNM) J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4
    ρ hρ.le hR hU3 hU4
  have hn3:=rawTopNativeActualNoiseRootPinComplete432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ
    P hLift hL φ hφ0 hφ rad hUnique a b 3 (by norm_num) (by norm_num) ρ hρ.le
  have hn4:=rawTopNativeActualNoiseRootPinComplete432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ
    P hLift hL φ hφ0 hφ rad hUnique a b 4 (by norm_num) (by norm_num) ρ hρ.le
  exact ⟨hρ,rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ h3 hn3,
    rawTopNativeTensorRootSumRootPin432 _ _ _ ρ _ _ _ _ h4 hn4⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPhysicalRootedP3P4Price432
