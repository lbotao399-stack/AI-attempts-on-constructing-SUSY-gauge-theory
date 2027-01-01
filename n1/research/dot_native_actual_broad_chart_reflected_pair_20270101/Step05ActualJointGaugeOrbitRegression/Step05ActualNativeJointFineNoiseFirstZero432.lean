import Step05ActualNativeJointFineNoiseSemantic432
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! True original joint fine/noise action is nonnegative and vanishes on
the registered identity gauge, so its first differential is zero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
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
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


open scoped NNReal ENNReal Matrix.Norms.L2Operator
local notation "X" => RawTopActualJointAllInput432 N M

theorem rawTopNativeSignedFineGroupNonnegative432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(hcd:0≤row.cdfine)
    (cut center:RawTopOrdinaryCoordinate432 N)(U:Config N.val):
    0≤rawTopNativeSignedFineGroupScalar432 N steps row cut center U:=by
  unfold rawTopNativeSignedFineGroupScalar432
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro h _
    unfold rawTopNativePhysicalFineGroupScalar432
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro p _
    exact add_nonneg (mul_nonneg hcd (by positivity)) (div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by norm_num))
  · positivity

theorem rawTopNativeSignedFineGroupFlatZero432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N):
    rawTopNativeSignedFineGroupScalar432 N steps row cut center U0=0:=by
  have hSigned(h:RawTopOrdinarySignedChannel432):rawTopNativeSignedConfig432 N cut center h U0=U0:=by
    funext e
    simp [rawTopNativeSignedConfig432]
  have hCov(x:Site N.val)(p:List Step)(i j:Fin 4):rawTopNativePhysicalCovFaceGroup432 U0 x p i j=1:=by
    unfold rawTopNativePhysicalCovFaceGroup432 rawTopPositiveSquareGroup432
    simp
  have hell(x:Site N.val)(p:HistTwo)(a:Fin 3):rawTopNativeGroupEllValue432 N steps row U0 x p a=0:=by
    unfold rawTopNativeGroupEllValue432
    simp_rw [hCov,curvature,fund_one]
    have hc(a:Fin 3):colorCoeff (1:Mat2) a=0:=by simp [colorCoeff,traceReal,colorBasis_trace]
    simp [hc]
  have hChord(x:Site N.val)(p:HistTwo):chord (rawTopPositiveSquareGroup432 U0 x (orderedFaceAxis p 0) (orderedFaceAxis p 1))=0:=by
    simp [rawTopPositiveSquareGroup432,chord,fund_one,traceReal,Matrix.trace,Fin.sum_univ_two]
  unfold rawTopNativeSignedFineGroupScalar432 rawTopNativePhysicalFineGroupScalar432
  simp_rw [hSigned,hChord,hell]
  simp

theorem rawTopNativeJointFineNoiseFirstZero432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0≤row.cdfine)(hκ:0≤step.κ)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hc:∀y,rawTopOriginalCenter432 G rad U0 y=1):
    iteratedFDeriv ℝ 1 (rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut) 0=0:=by
  let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  have hFlat:rawTopPhysicalRealFrame432 (0:RawTopPhysicalPotential432 N.val) 1=U0:=by
    funext e
    unfold rawTopPhysicalRealFrame432
    have hz:(fun a:Fin 3=>(1:ℝ)*(0:RawTopPhysicalPotential432 N.val) e a)=(0:Fin 3→ℝ):=by
      funext a
      simp
    rw [hz]
    exact actualOldFrameExpZero432
  have h0:F 0=0:=by
    unfold F rawTopNativeJointFineNoiseAction432
    rw [map_zero,hFlat]
    dsimp only
    rw [rawTopNativeSignedFineGroupFlatZero432,
      rawTopNativeJointNoiseFieldZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδ hsmall hQpos hδQ hc]
    simp
  have hmin:IsLocalMin F 0:=by
    apply Filter.Eventually.of_forall
    intro p
    rw [h0]
    exact add_nonneg (rawTopNativeSignedFineGroupNonnegative432 steps row hcd cut center _)
      (rawTopNativeJointNoiseFieldNonnegative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad hκ a b hδQ p)
  have hf:=hmin.fderiv_eq_zero
  ext m
  rw [iteratedFDeriv_one_apply,hf]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineGroupFlatZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseFirstZero432
