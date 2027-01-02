import Step05ActualNativeRawPredictorMaskGerm432
import Step05ActualNativeWeightedConnectorMeanJet432
import Step05ActualNativeFixedNormalizedMeanJet432
import ActualOldNativeJointSameBorelFlatIFTGiven432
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

/-! Physical actual selected predictor at the flat germ: weighted
matrix mean contractive for the literal decoder fiber weights, then
the original compact normalization. A connector jet bound common
before period remains common for the exact same selected predictor. -/
theorem rawTopNativeActualPredictorUniformPrice432(a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (D:ℝ)(hD:1≤D)
    (hs:∀d:TagB,ContDiffAt ℝ ⊤ (fun t:A=>fundamental (rawConnector432 G (V t) a e d)) 0)
    (hJet:∀ d:TagB,∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k
      (fun t:A=>fundamental (rawConnector432 G (V t) a e d)) 0‖≤D^k):
    ContDiffAt ℝ ⊤ (fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e)) 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k
      (fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e)) 0‖≤k.factorial*rawTopNativeActualNormalizedMeanConst432*D^k:=by
  let Q:=rawTopNativeMatrixMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e
  have hQeq:Q=(fun t:A=>∑d:TagB,rawBondWeight432 G e d • fundamental (rawConnector432 G (V t) a e d)):=by
    funext t
    unfold Q rawTopNativeMatrixMean432
    simp [Complex.real_smul]
  have hQ:ContDiffAt ℝ ⊤ Q 0:=by
    rw [hQeq]
    apply ContDiffAt.sum
    intro d _
    exact (contDiffAt_const (c:=rawBondWeight432 G e d) (x:=(0:A))).smul (hs d)
  have hQ0:Q 0=1:=by
    dsimp [Q,rawTopNativeMatrixMean432]
    rw [actualOldPhysicalInsertedFieldZero432]
    simp only [actualOldNativeRawConnectorFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e _ hδ hsmall,
      fund_one,←Finset.sum_smul]
    rw [rawBondWeightUnit432 G e,one_smul]
  have hQJet(k:ℕ)(hk:1≤k)(hk4:k≤4):‖iteratedFDeriv ℝ k Q 0‖≤D^k:=by
    rw [hQeq]
    exact rawTopNativeWeightedMeanJet432 (rawBondWeight432 G e) (rawBondWeightNonneg432 G e)
      (rawBondWeightUnit432 G e) (fun t:A=>fun d:TagB=>fundamental (rawConnector432 G (V t) a e d)) 0 k
      _ (by positivity) (fun d=>(hs d).of_le (by simp)) (fun d=>hJet d k hk hk4)
  have hOK:=rawTopNativeRawBondOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ 0 0
  have he:(fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e))=ᶠ[𝓝 0]
      (fun t:A=>actualFirstProtectedNormalizedMean432 (Q t)):=by
    filter_upwards [hOK] with t ht
    unfold rawPredictor432 rawSelectedBond432
    simp only [dif_pos ht]
    rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
    unfold normalizedVector
    rw [map_smul,←rawTopNativeMatrixMeanLiteral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e t]
    unfold actualFirstProtectedNormalizedMean432
    have hnorm:Real.sqrt ((Matrix.trace (star (Q t)*Q t)).re/2)=‖rawBondAverage432 G (V t) a e‖:=by
      unfold Q
      rw [rawTopNativeMatrixMeanLiteral432,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    change (_ • Q t)= ((_ : ℂ) • Q t)
    rw [hnorm]
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv]
  obtain ⟨_,_,hNormS,_⟩:=rawTopNativeActualNormalizedMeanFixedJet432
  have hS:ContDiffAt ℝ ⊤ (fun t:A=>actualFirstProtectedNormalizedMean432 (Q t)) 0:=by
    rw [←hQ0] at hNormS
    exact hNormS.comp 0 hQ
  refine ⟨hS.congr_of_eventuallyEq he,?_⟩
  intro k hk hk4
  have hh:=rawTopNativeActualNormalizedMeanExplicitJet432 Q 0 k hk4 hQ0 (hQ.of_le (by simp)) D (fun i hi hi' =>hQJet i hi (hi'.trans hk4))
  rw [(he.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds]
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPredictorUniformPrice432
