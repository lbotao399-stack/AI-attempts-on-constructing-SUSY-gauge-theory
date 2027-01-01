import Step05ActualNativeRawJointNoiseMultivariate432
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Step05ActualNativeRawPredictorFlatValue432
import Step05ActualNativeRawCenterFlatAllSites432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

local notation "X" => RawTopActualJointAllInput432 N M

theorem rawTopIteratedFDerivLineAtZero432 {Y:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (f:Y→ℝ)(hf:ContDiffAt ℝ ⊤ f 0)(v:Y)(k:ℕ):
    iteratedFDeriv ℝ k (fun s:ℝ=>f (s • v)) 0 (fun _=>1)=
      iteratedFDeriv ℝ k f 0 (fun _=>v):=by
  let g:ℝ→L[ℝ]Y:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hfc:ContDiffWithinAt ℝ ⊤ f Set.univ 0:=hf.contDiffWithinAt
  obtain ⟨u,hu,h0,hs⟩:=hfc.contDiffOn' (m:=⊤) le_rfl (by simp)
  have hOn:ContDiffOn ℝ ⊤ f u:=by simpa using hs
  have hu':IsOpen (g ⁻¹' u):=hu.preimage g.continuous
  have hg0:g 0∈u:=by simpa using h0
  have hh:=g.iteratedFDerivWithin_comp_right hOn hu.uniqueDiffOn hu'.uniqueDiffOn hg0 (i:=k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hu' hg0,iteratedFDerivWithin_of_isOpen _ hu hg0] at hh
  have he:=congrArg (fun p:ContinuousMultilinearMap ℝ (fun _ :Fin k=>ℝ) ℝ=>p (fun _=>1)) hh
  simpa [g,Function.comp_def,ContinuousMultilinearMap.compContinuousLinearMap_apply] using he

theorem rawTopActualJointNoiseCoeffMultilinear432 (κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (hf:ContDiffAt ℝ ⊤ (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0)
    (fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)(k:ℕ):
    rawTopOriginalJointNoiseCoeff432 G κ rad a b hδQ fine χ coarse k=
      (iteratedFDeriv ℝ k (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0
        (fun _=>rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse))/(Nat.factorial k:ℝ):=by
  unfold rawTopOriginalJointNoiseCoeff432
  congr 1
  have hfield:=rawTopIteratedFDerivLineAtZero432 _ hf (rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse) k
  simp_rw [rawTopNativeJointNoiseFieldRadial432] at hfield
  exact hfield

theorem rawTopNativeJointNoiseFieldNonnegative432 (κ rad:ℝ)(hk:0≤κ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(p:X):
    0≤rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ p:=by
  unfold rawTopNativeJointNoiseField432
  apply mul_nonneg (div_nonneg hk (by norm_num))
  apply Finset.sum_nonneg
  intro e _
  rw [traceReal_eq,←chord_sq]
  positivity

theorem rawTopNativeJointNoiseFieldZero432(κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (hc:∀y,rawTopOriginalCenter432 G rad U0 y=1):
    rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ 0=0:=by
  unfold rawTopNativeJointNoiseField432 rawTopOriginalJointBond432 rawTopOriginalCenteredBond432
  have hExp:actualFrameExpGroup (fun _ : Fin 3=>(0:ℝ))=1:=actualOldFrameExpZero432
  simp only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,actualOldPhysicalInsertedFieldZero432,hc,
    hExp,actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a _ b hδ hsmall hQpos hδQ,
    one_mul,mul_one,inv_one,fund_one]
  norm_num [traceReal,Matrix.trace,Fin.sum_univ_two]

theorem actualOldNativeRawJointNoiseHomogeneous432 (κ:ℝ)(hk:0≤κ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    ∃rad:ℝ,0<rad∧
      (ContDiffAt ℝ ⊤ (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0)∧
      (∀(fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)(k:ℕ),
        rawTopOriginalJointNoiseCoeff432 G κ rad a b hδQ fine χ coarse k=
          (iteratedFDeriv ℝ k (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0
            (fun _=>rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse))/(Nat.factorial k:ℝ))∧
      (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ 0=0)∧
      (fderiv ℝ (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0=0):=by
  obtain ⟨rad,hr,ψ,hψ0,hψ,he⟩:=actualOldNativeRawCenterFlatAllSites432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδ hsmall
  have hf:=actualOldNativeRawJointNoiseMultivariateSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ a b
    hδ hsmall hQpos hδQ rad ψ hψ he
  have hc:∀y,rawTopOriginalCenter432 G rad U0 y=1:=by
    intro y
    have hh:=he.self_of_nhds y
    simpa [actualOldPhysicalInsertedFieldZero432,hψ0,actualOldFrameExpZero432] using hh
  have hz:=rawTopNativeJointNoiseFieldZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδ hsmall hQpos hδQ hc
  refine ⟨rad,hr,hf,fun fine χ coarse k=>rawTopActualJointNoiseCoeffMultilinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ hf fine χ coarse k,hz,?_⟩
  apply IsLocalMin.fderiv_eq_zero
  apply Filter.Eventually.of_forall
  intro p
  rw [hz]
  exact rawTopNativeJointNoiseFieldNonnegative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad hk a b hδQ p

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopIteratedFDerivLineAtZero432
#print axioms Step17Source.Occupied.Marked.rawTopActualJointNoiseCoeffMultilinear432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawJointNoiseHomogeneous432
