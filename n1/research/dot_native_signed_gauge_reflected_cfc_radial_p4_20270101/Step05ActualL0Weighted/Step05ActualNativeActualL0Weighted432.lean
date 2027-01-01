import Step05ActualNativeT0Weighted432
import Step05ActualNativeRectangularWeightedAdd432
import Step05ActualNativePfineWeighted432
import Step05ActualNativeX0Weighted432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851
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
local instance actuall0weightedMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualL0Weighted432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)(S:ℕ)
    (hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (ρ:ℝ)(hρ:0<ρ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let b:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let B:=144*(Real.exp ρ)^2+((step.L:ℝ)⁻¹)^2
    let m:=((step.L:ℝ)⁻¹)^2
    let W:=1+B/20
    let q:=(20-m)/20
    let γ:=splitRate ρ W q
    let η:=γ/2
    let CT:=m*((20:ℝ)⁻¹*splitConstant ρ W q)
    let KT:=CT*3*(step.L:ℝ)^4*nativeShellConstant η
    let BX:=3*((Fintype.card I:ℝ)+(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2)
    let CX:=Real.sqrt BX*Real.exp ((η+1)*(S+K:ℝ))
    let KX:=CX*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1+3*(step.L:ℝ)^4*nativeShellConstant 1)
    let KR:=24*Real.exp η
    let KL:=(1+KT+KT^2+KT^3)*KR+m*KT^3*KX
    0<η∧rawTopNativeRectCap432 a b η (rawTopOriginalL0432 N M G rad step) KL:=by
  intro a b B m W q γ η CT KT BX CX KX KR KL
  let f:=rawTopNativeFineSlotAnchor432 N M step.L
  let T0:=rawTopOriginalT0432 N step
  let R:=rawTopOriginalRfine432 N
  let Pf:=rawTopOriginalPfine432 N M
  let X0:=rawTopOriginalX0432 N M G rad step
  obtain ⟨hγ,hKT,hTr,hTc⟩:=rawTopNativeT0WeightedRowsCols432 N M step hNM ρ hρ
  have hη:0<η:=by unfold η;linarith
  have hT:rawTopNativeRectCap432 a a η T0 KT:=⟨hKT,hTr,hTc⟩
  obtain ⟨hRr,hRc⟩:=rawTopNativeRfineWeightedRowsCols432 N M step.L hNM η hη.le
  have hR:rawTopNativeRectCap432 f a η R KR:=by
    refine ⟨by unfold KR;positivity,?_,hRc⟩
    intro e
    exact (hRr e).trans (by unfold KR;linarith [Real.exp_pos η])
  have hRt:=rawTopNativeRectCapTranspose432 f a η R KR hR
  have hPf:rawTopNativeRectCap432 f b η Pf 1:=rawTopNativePfineWeightedCap432 N M step.L η
  obtain ⟨hXr,hXc⟩:=rawTopNativeX0WeightedRowsCols432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall
    K hLen S hSite hParent η hη.le
  have hCX:0≤CX:=by unfold CX;positivity
  have hS0:0≤nativeShellConstant 1:=tsum_nonneg (fun _=>by positivity)
  have hKX:0≤KX:=by unfold KX;positivity
  have hX:rawTopNativeRectCap432 a b η X0 KX:=by
    refine ⟨hKX,?_,?_⟩
    · intro i
      refine (hXr i).trans ?_
      unfold KX
      exact mul_le_mul_of_nonneg_left (by linarith [show 0≤3*(step.L:ℝ)^4*nativeShellConstant 1 by positivity]) hCX
    · intro j
      refine (hXc j).trans ?_
      unfold KX
      exact mul_le_mul_of_nonneg_left (by linarith [show 0≤3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1 by positivity]) hCX
  let hOne:rawTopNativeRectCap432 a a η (1:Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ) 1:=
    rawTopNativeRectCapOne432 a η
  have hT2:rawTopNativeRectCap432 a a η (T0^2) (KT^2):=by
    simpa only [pow_two] using rawTopNativeRectCapProduct432 a a a η hη.le T0 T0 KT KT hT hT
  have hT3:rawTopNativeRectCap432 a a η (T0^3) (KT^3):=by
    simpa only [pow_succ] using rawTopNativeRectCapProduct432 a a a η hη.le (T0^2) T0 (KT^2) KT hT2 hT
  have hPoly:rawTopNativeRectCap432 a a η (1+T0+T0^2+T0^3) (1+KT+KT^2+KT^3):=
    rawTopNativeRectCapAdd432 a a η (1+T0+T0^2) (T0^3) (1+KT+KT^2) (KT^3)
      (rawTopNativeRectCapAdd432 a a η (1+T0) (T0^2) (1+KT) (KT^2)
        (rawTopNativeRectCapAdd432 a a η 1 T0 1 KT hOne hT) hT2) hT3
  have hFirst:=rawTopNativeRectCapProduct432 a a f η hη.le (1+T0+T0^2+T0^3) Rᵀ (1+KT+KT^2+KT^3) KR hPoly hRt
  have hFirst':rawTopNativeRectCap432 a b η ((1+T0+T0^2+T0^3)*Rᵀ*Pf) ((1+KT+KT^2+KT^3)*KR):=by
    simpa only [mul_one] using rawTopNativeRectCapProduct432 a f b η hη.le ((1+T0+T0^2+T0^3)*Rᵀ) Pf ((1+KT+KT^2+KT^3)*KR) 1 hFirst hPf
  have hSecond:=rawTopNativeRectCapProduct432 a a b η hη.le (T0^3) X0 (KT^3) KX hT3 hX
  have hm:0≤m:=by unfold m;positivity
  have hSecond':rawTopNativeRectCap432 a b η (m•(T0^3*X0)) (m*KT^3*KX):=by
    simpa only [abs_of_nonneg hm,mul_assoc] using rawTopNativeRectCapSMul432 a b η m (T0^3*X0) (KT^3*KX) hSecond
  exact ⟨hη,rawTopNativeRectCapAdd432 a b η _ _ _ _ hFirst' hSecond'⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualL0Weighted432
