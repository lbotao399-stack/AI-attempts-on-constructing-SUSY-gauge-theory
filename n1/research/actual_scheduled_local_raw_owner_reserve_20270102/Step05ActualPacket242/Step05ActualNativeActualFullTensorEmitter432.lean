import Step05ActualNativeActualFullTensorForce432
import Step05ActualNativeFullJointActionQuartic432
import Step05ActualNativeActualFullCubicRadial432
import Step05ActualNativePriorMultivarSignedFour432

/-! Actual radial regression on every finite physical direction: choose its own
genuine positive radius, without any bound callback, and identify the
multivariate Taylor tensors with original P2 and fine/noise P3. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators ContDiff Topology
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
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


open scoped NNReal ENNReal Matrix.Norms.L2Operator
local notation "X" => RawTopActualJointAllInput432 N M
local instance :DecidableEq (RawTopNativeJointAllSlot432 N M):=Classical.decEq _

/-! Actual native ordinary Wilson old-history stationary emitter is
exactly its full numbered P3/P4 tensor on literal A0B, and the
original quartic exchange of two numbered cubic forces with the
same true completed Q0 inverse. No fitted field, replacement Q,
or independent polynomial/force callback. The aggregate tensors
here do not yet provide rooted before-period masses. -/
theorem rawTopNativeActualFullTensorEmitter432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (B:RawTopPhysicalPotential432 M.val):
    let F:=rawTopNativeFullJointActionFour432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
    let P3:=fun (_:Unit)=>rawTopNativeJointAllDerivativeTensor432 N M F 3
    let P4:=fun (_:Unit)=>rawTopNativeJointAllDerivativeTensor432 N M F 4
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    let p:=rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)
    let f:=fun j:RawTopOriginalJointTangent432 N M=>rawTopNativeTensorForce432 P3 p (rawTopNativeJointTangentSlot432 (N:=N) (M:=M) j)
    let L0:=rawTopOriginalL0432 N M G rad step
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut+L0ᵀ*L0
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cut old3 B=rawTopNativeTensorPolynomial432 P3 p∧
    rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cut old3 old4 B=
      rawTopNativeTensorPolynomial432 P4 p-(1/2:ℝ)*dotProduct f (Q⁻¹*ᵥ f):=by
  intro F P3 P4 v p f L0 Q
  have h:=rawTopNativeActualFullTensorForce432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4 B
  refine ⟨h.1 v B,?_⟩
  have hf:rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B=f:=funext h.2
  have h4:=rawTopNativeFullJointActionQuartic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4
  have hPoly:rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B=rawTopNativeTensorPolynomial432 P4 p:=by
    rw [←h4.2 v B]
    unfold rawTopNativeTensorPolynomial432 P4 p
    simp only [Fintype.sum_unique]
    exact rawTopNativeJointAllDerivativeTensorDiagonal432 N M F 4 (rawTopNativePackJoint432 (N:=N) (M:=M) v B)
  unfold rawTopOriginalNativeOutputQuartic432
  change rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B-
    (1/2:ℝ)*dotProduct (rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B)
      (Q⁻¹*ᵥ rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B)=_
  rw [hPoly,hf]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFullTensorEmitter432
