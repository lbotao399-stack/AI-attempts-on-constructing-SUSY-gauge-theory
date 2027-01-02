import Step05ActualNativeActualNoiseTensorRootPin432
import Step05ActualNativeActualNoiseTensorPoint432
import Step05ActualNativeRootPinAlgebra432

/-! Native compact joint bond root and pinned mass from the actual
fixed before-period local based/center branches and actual complete
read roster. Same normalized raw predictor and original κ/2. -/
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



local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))

open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix.Norms.L2Operator
local instance noiseRootMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)

def rawTopNativeActualNoiseRootPinBudget432(P k:ℕ)(ρ B κ:ℝ):ℝ:=
  let D:ℝ:=(2*(8*P/step.L)+3:ℕ)
  let AA:=Real.exp D*(3*(4*(step.L:ℝ)^4+5)*nativeShellConstant 1)
  let H:=Real.exp D*(12*nativeShellConstant 1)
  |κ/2| *((1+H)*(AA^k*B*Real.exp (ρ*(k:ℝ)*D)))

theorem rawTopNativeActualNoiseRootPinComplete432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (P:ℕ)(hLift:∀i j,|T.lift i j|≤(P:ℤ))(hL:step.L≤8*P)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(k:ℕ)(hk:1≤k)(hk4:k≤4)(ρ:ℝ)(hρ:0≤ρ):
    let D0:=rawTopNativeActualNoiseFactorConst432 (step:=step) ψ h0 hψ φ hφ*(1+P+step.L:ℝ)
    let B:ℝ:=(rawTopNativeActualNoiseTraceConst432*D0)^k/(k.factorial:ℝ)
    let T0:=fun e:Link M.val=>rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e k
    rawTopNativeRootPinBound432 (fun e:Link M.val=>toNativeSite e.1)
      (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ (fun e q=>(step.κ/2)*T0 e q)
      (rawTopNativeActualNoiseRootPinBudget432 (step:=step) P k ρ B step.κ):=by
  intro D0 B T0
  have hPt(e:Link M.val):=rawTopNativeActualNoiseTensorPoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ
      P hLift φ hφ0 hφ rad hUnique a b e
  have hB:0≤B:=by
    have e:Link M.val:=Classical.choice inferInstance
    have q:Fin k→W:=fun _=>Classical.choice inferInstance
    exact (abs_nonneg _).trans ((hPt e).2 k hk hk4 q)
  have h:=rawTopNativeActualNoiseTensorRootPin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ hδ hsmall hQpos
    P hLift hL k ρ B hρ hB (fun e=>(hPt e).1.of_le (by simp)) (fun e q=>(hPt e).2 k hk hk4 q)
  let D:ℝ:=(2*(8*P/step.L)+3:ℕ)
  let AA:=Real.exp D*(3*(4*(step.L:ℝ)^4+5)*nativeShellConstant 1)
  let H:=Real.exp D*(12*nativeShellConstant 1)
  let C:=AA^k*B*Real.exp (ρ*(k:ℝ)*D)
  have hS:0≤nativeShellConstant 1:=tsum_nonneg fun _=>by positivity
  have hH:0≤H:=by unfold H;positivity
  have hC:0≤C:=by unfold C AA;positivity
  have hp:rawTopNativeRootPinBound432 (fun e:Link M.val=>toNativeSite e.1) (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ
      T0 ((1+H)*C):=by
    refine ⟨mul_nonneg (by linarith) hC,?_,?_⟩
    · intro e;exact (h.1 e).trans (by nlinarith)
    · intro s q;exact (h.2 s q).trans (by nlinarith)
  exact rawTopNativeRootPinScale432 _ _ ρ T0 (step.κ/2) _ hp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseRootPinComplete432
