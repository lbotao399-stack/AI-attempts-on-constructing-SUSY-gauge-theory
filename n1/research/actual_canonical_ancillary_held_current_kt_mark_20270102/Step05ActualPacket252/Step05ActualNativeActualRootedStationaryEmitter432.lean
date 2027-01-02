import Step05ActualNativeActualPhysicalRootedPolynomial432

/-! Literal physical stationary emitted cubic/quartic coefficient
on the actual rooted populations, not the aggregate Unit tensor.
The force is differentiated through the exact rooted polynomial and
exchanged against the SAME original completed physical Q0 inverse. -/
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
local instance :DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))


theorem rawTopNativeActualRootedStationaryEmitter432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    let P3:=rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3
    let P4:=rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    let p:=rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)
    let f:=fun j:RawTopOriginalJointTangent432 N M=>rawTopNativeTensorForce432 P3 p (rawTopNativeJointTangentSlot432 (N:=N) (M:=M) j)
    let L0:=rawTopOriginalL0432 N M G rad step
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut+L0ᵀ*L0
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cut old3 B=rawTopNativeTensorPolynomial432 P3 p∧
    rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cut old3 old4 B=
      rawTopNativeTensorPolynomial432 P4 p-(1/2:ℝ)*dotProduct f (Q⁻¹*ᵥ f):=by
  intro P3 P4 v p f L0 Q
  have h3(w:Y)(C:RawTopPhysicalPotential432 M.val):rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 w C=
      rawTopNativeTensorPolynomial432 P3 (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) w C)):=
    rawTopNativeActualPhysicalRootedCubicPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      J steps hA hJ κmin hmin hκ row hRow cut old3 u hu hOld3 w C (fun e=>(hs e).of_le (by norm_num))
  have h4:=rawTopNativeActualPhysicalRootedQuarticPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4 v B hs
  have hf:rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B=f:=by
    funext j
    exact rawTopNativeActualEmitterTensorForceReceiver432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      rad a b hδQ steps row cut old3 P3 h3 B j
  refine ⟨h3 v B,?_⟩
  unfold rawTopOriginalNativeOutputQuartic432
  change rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B-
    (1/2:ℝ)*dotProduct (rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B)
      (Q⁻¹*ᵥ rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B)=_
  rw [h4,hf]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRootedStationaryEmitter432
