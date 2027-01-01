import Step05ActualNativeRawPredictorFlatSmooth432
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

theorem actualOldNativeRawPredictorFlatValue432(a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    rawPredictor432 G U0 a b hδQ e=1:=by
  have hAvg:rawBondAverage432 G U0 a e=qvec (1:SU2):=by
    unfold rawBondAverage432 actualAvg
    simp only [actualOldNativeRawConnectorFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e _ hδ hsmall,←Finset.sum_smul]
    rw [rawBondWeightUnit432 G e,one_smul]
  have hn:‖rawBondAverage432 G U0 a e‖=1:=by rw [hAvg,qvecNorm]
  have hOK:rawBondOK432 G U0 a e:=by
    change 1-‖rawBondAverage432 G U0 a e‖<δQ
    simpa [hn] using hQpos
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (rawPredictor432 G U0 a b hδQ e)=fundamental 1
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos hOK]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  simp only [normalizedVector,hAvg,qvecNorm,inv_one,one_smul,actualOldNativeRawQuaternionMatrixQVec432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPredictorFlatValue432
