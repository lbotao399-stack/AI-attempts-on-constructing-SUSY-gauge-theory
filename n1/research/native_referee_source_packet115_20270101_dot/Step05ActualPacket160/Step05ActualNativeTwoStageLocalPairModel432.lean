import Step05ActualNativeTwoStageActualPredictorModel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

local notation "Y"=>A×A
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

def rawTopNativeTwoStageLocalPairConnector432(ψL ψR:F→Z)(U0:Config N.val)(e:Link M.val)(d:TagB)(p:Y):Mat2:=
  let yL:=e.1
  let yR:=advance e.1 e.2
  let xL:=(G).sampleLeft e d
  let xR:=(G).sampleRight e d
  rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψL U0 yL xL p*
    rawTopNativeTwoStageWordMatrix432 U0 (rawTopNativePathDescriptors432 ((G).site yL xL) (List.replicate (G).L (.inl e.2))) p*
    star (rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψR U0 yR xR p)

def rawTopNativeTwoStageLocalPairMean432(ψL ψR:F→Z)(U0:Config N.val)(e:Link M.val)(p:Y):Mat2:=
  ∑d:TagB,(rawBondWeight432 G e d:ℂ) • rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e d p

def rawTopNativeTwoStageLocalPairPredictor432(ψL ψR:F→Z)(U0:Config N.val)(e:Link M.val)(p:Y):Mat2:=
  actualFirstProtectedNormalizedMean432 (rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e p)

theorem rawTopNativeTwoStageLocalPairConnectorExact432(ψL ψR:F→Z)(U0:Config N.val)(p:Y)(e:Link M.val)(d:TagB)(a:Site M.val→TagA)
    (hzL:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψL U0 e.1 p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hzR:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψR U0 (advance e.1 e.2) p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))
    (hOKL:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hOKR:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e d p=
      fundamental (rawConnector432 G (rawTopNativeTwoStageInsertedField432 U0 p) a e d):=by
  unfold rawTopNativeTwoStageLocalPairConnector432
  dsimp only
  rw [rawTopNativeTwoStageModelRootedExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL U0 p e.1 _ hzL hOKL hδ hsmall,
    rawTopNativeTwoStageModelRootedExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψR U0 p (advance e.1 e.2) _ hzR hOKR hδ hsmall]
  rw [rawTopNativeTwoStagePathMatrixExact432,←actualOldPhysicalPathMatrixInsertion432,←actualFramePathGroupRead432,actualOldRawFramePathGroupAtZero432]
  unfold rawConnector432 rawSelectedFrame432
  simp only [rawTopNativeTwoStageInsertedField432] at hOKL hOKR ⊢
  rw [if_pos hOKL,if_pos hOKR]
  simp only [fund_mul,fund_inv]

theorem rawTopNativeTwoStageLocalPairMeanExact432(ψL ψR:F→Z)(U0:Config N.val)(p:Y)(e:Link M.val)(a:Site M.val→TagA)
    (hzL:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψL U0 e.1 p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hzR:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψR U0 (advance e.1 e.2) p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))
    (hOKL:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hOKR:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e p=
      actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (rawTopNativeTwoStageInsertedField432 U0 p) a e):=by
  unfold rawTopNativeTwoStageLocalPairMean432 rawBondAverage432 actualAvg
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul,actualOldNativeRawQuaternionMatrixQVec432,rawTopNativeTwoStageLocalPairConnectorExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 p e d a hzL hzR hOKL hOKR hδ hsmall]
  ext i j
  simp [Complex.real_smul,Matrix.smul_apply]

theorem rawTopNativeTwoStageLocalPairPredictorExact432(ψL ψR:F→Z)(U0:Config N.val)(p:Y)(e:Link M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (hzL:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψL U0 e.1 p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hzR:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψR U0 (advance e.1 e.2) p=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))
    (hOKL:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) e.1)
    (hOKR:rawSiteOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) (advance e.1 e.2))(hBond:rawBondOK432 G (rawTopNativeTwoStageInsertedField432 U0 p) a e)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    rawTopNativeTwoStageLocalPairPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e p=
      fundamental (rawPredictor432 G (rawTopNativeTwoStageInsertedField432 U0 p) a b hδQ e):=by
  unfold rawTopNativeTwoStageLocalPairPredictor432
  rw [rawTopNativeTwoStageLocalPairMeanExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 p e a hzL hzR hOKL hOKR hδ hsmall]
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos hBond]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  unfold normalizedVector actualFirstProtectedNormalizedMean432
  rw [map_smul,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalPairConnectorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalPairMeanExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalPairPredictorExact432
