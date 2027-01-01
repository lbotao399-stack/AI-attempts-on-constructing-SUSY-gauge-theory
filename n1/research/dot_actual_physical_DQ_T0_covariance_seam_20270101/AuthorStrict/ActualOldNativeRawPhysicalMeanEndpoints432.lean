import ActualOldNativeRawPhysicalUniformMean432
import ActualOldNativeRawDecodedConnectorEndpoints432
import ActualOldRawPushWeightMean432
import ActualOldDirectReferenceDQCore432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeRawSiteOKUniformUnique432

/-! True finite decoder multiplicities and literal physical sample
group bank at zero strike, no independent fitted Q. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualNativeQuaternionChord851
open XuGap.ActualRepairCompactAngle851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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
variable (a:Site M.val→TagA)(U:Config N.val)
variable (e:Link M.val)
variable
  (hminL:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun c=>T.z e.1 (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24) q)
  (hminR:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun c=>T.z (advance e.1 e.2) (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24) q)
  (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
local notation "D" => fun e=>actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e

include hminL hminR hδF hF
theorem actualOldNativeRawDecodedPhysicalSampleEndpoints432
    (d:ActualFirstVariableOffsetChoice step.L step.J)
    (hm:member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawConnector432 G U a e (decode e d)=actualOldNativePhysicalSampleGroup432 N U ((D) e) d:=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have hUnique:∀(y:Site M.val),rawSiteOK432 G U y→∀h k:I→SU2,h T.r0=1→k T.r0=1→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k:=by
    intro y hOK h k hr kr hh hk
    exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
      hδF actualOldNativeUniformRho432 hερ hsmall hBρ hBπ (hs.2.2.2 I) hOK h k hr kr hh hk
  rw [actualOldNativeRawDecodedConnectorEndpointRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U e hminL hminR hUnique d hm hL hR]
  unfold actualOldNativePhysicalSampleGroup432 actualOldNativeBasedLogRootRead432
  simp only [actualFirstSharedSiteBondRecord432]
  simp only [mul_inv_rev,actualOldFrameExpGroupNegInv432,inv_inv]
  rw [actualOldNativeSignedReverseTransport432]
  group

theorem actualOldNativeRawPhysicalMeanEndpoints432
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawBondAverage432 G U a e=actualOldNativePhysicalQuaternionAverage432 N U ((D) e):=by
  unfold rawBondAverage432 rawBondWeight432
  rw [actualOldRawPushWeightMean432]
  unfold actualOldNativePhysicalQuaternionAverage432
  apply Finset.sum_congr rfl
  intro d _
  rw [actualOldRawUniformOffsetWeight432]
  exact congrArg (fun q=> (1/(step.L:ℝ)^(4*step.J)) • qvec q)
    (actualOldNativeRawDecodedPhysicalSampleEndpoints432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U
      e hminL hminR hδF hF d (hm d) hL hR)

theorem actualOldNativeRawPhysicalNormalizedMeanEndpoints432(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e):
    fundamental (rawPredictor432 G U a b hδQ e)=actualOldDirectReferencePredictorMatrix432 N U ((D) e):=by
  have he:=actualOldNativeRawPhysicalMeanEndpoints432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U
    e hminL hminR hδF hF hm hL hR
  have hn:=rawBondOKNonzero432 G U a e hδQ hBond
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos hBond]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  rw [he]
  unfold normalizedVector
  rw [map_smul,actualOldNativePhysicalQuaternionAverageMatrix432]
  unfold actualOldDirectReferencePredictorMatrix432 actualFirstProtectedNormalizedMean432
  rw [←actualOldNativePhysicalQuaternionAverageMatrix432,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPhysicalNormalizedMeanEndpoints432
