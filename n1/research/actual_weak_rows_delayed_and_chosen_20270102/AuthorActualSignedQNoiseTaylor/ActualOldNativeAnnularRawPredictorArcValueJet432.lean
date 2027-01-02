import ActualOldNativeVectorLineDerivativePrice432
import Step05ActualNativeTwoStageWeakPredictorGerm432
import Step05ActualNativeActualPredictorExternalValueJet432
import ActualOldNativeSameDirectionInsertionAdd432
import ActualOldNativeScalarLineJetShift432
import Step05ActualNativeMat2StarCLM432
import Step05ActualNativeTwoStageWeakGerm432
import Step05ActualNativeTwoStageModelPredictorUniformOrder432
import Step05ActualNativeActualSelectedDQTwoStageReceiver432
import Step05ActualNativeActualRootedFromSameBorel432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualNativeBasedPhysicalUniformReentry432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualNativeAdjointPathLipschitz851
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>A×A
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I


/-- Same actual raw selected weak predictor value along the complete
one-direction held arc. At each genuine weak base, the original
fixed-stage full fine model supplies C², and exact same-direction
insertion add identifies the shifted original arc. D before period
with fixed I,L,P. No independent numerical curve derivative. -/
theorem actualOldNativeAnnularRawPredictorArcValueJet432
    (ψ:Bank→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(U0:Config N.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(a:Site M.val→TagA)(b:Link M.val→TagB)(e:Link M.val)
    (hδQpos:0<δQ)(hδQsmall:δQ<1)
    (ε:ℝ)(hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hRad:∀bank:Bank,∀z:Z,‖bank-actualOldBasedFlatBank432‖≤ε→‖z‖≤3*actualOldNativeUniformLogBound432 ε→actualOldBasedFrameY432 bank z=0→ψ bank=z)
    (w0:A)(Vg:SU2)(c:Fin 3)
    (hArc:∀s∈Set.Icc (0:ℝ) 1,
      let U:=actualOldPhysicalInsertedField432 U0 (s•w0)
      rawBondOK432 G U a e ∧
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)≤ε) ∧
      (∀ᶠ U' in 𝓝 U,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U'
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)≤ε) ∧
      ‖rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ 2 ∧
      ‖rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) 0-actualOldBasedFlatBank432‖≤rawTopNativeWeakConnectorRadius432 ψ h0 hψ 2):
    let m:ℝ:=(1-δQ)^2
    let hm:0<m:=sq_pos_of_pos (sub_pos.mpr hδQsmall)
    let D:=2*rawTopNativeActualNormalizedCompactConst432 2 m hm*rawTopNativeWeakConnectorConst432 ψ h0 hψ 2*(1+P+step.L:ℝ)
    let Q:=fun s:ℝ=>rawPredictor432 G (actualOldPhysicalInsertedField432 U0 (s•w0)) a b hδQsmall.le e
    let f:=fun s:ℝ=>colorCoeff (fundamental (Vg*(Q s)⁻¹)) c
    ∀s∈Set.Icc (0:ℝ) 1,ContDiffAt ℝ 2 f s∧
      |iteratedDeriv 2 f s|≤‖rawTopColorCoeffCLM432 c‖*D^2*‖w0‖^2∧
      ∃aJet:Mat2, HasDerivAt (fun u:ℝ=>fundamental (Q u)) aJet s ∧ ‖aJet‖≤D*‖w0‖:=by
  intro m hm D Q f s hs
  let U:=actualOldPhysicalInsertedField432 U0 (s•w0)
  have h:=hArc s hs
  let F:=rawTopNativeTwoStageModelPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ U e
  have hJ:=rawTopNativeTwoStageWeakPredictorGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    ψ h0 hψ 2 U P hLift a b e hδQpos hδQsmall h.1 ε hε hεδ hεu hsmall hRad
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hVal:=rawTopNativeActualPredictorExternalValueJet432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U a b hδQsmall.le e (ContinuousLinearMap.id ℝ A) 1 le_rfl
    ContinuousLinearMap.norm_id_le F 2 hJ.2.1 hJ.2.2.2.1 D hJ.1 hJ.2.2.1
  let g:=fun x:A=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U x) a b hδQsmall.le e)
  have hg:ContDiffAt ℝ 2 g 0:=hVal.1
  have hG:‖iteratedFDeriv ℝ 2 g 0‖≤D^2:=by simpa only [g,ContinuousLinearMap.id_apply,one_mul] using hVal.2 2 le_rfl
  let L:Mat2→L[ℝ]ℝ:=(rawTopColorCoeffCLM432 c).comp
    ((rawTopNativeMat2LeftMulCLM432 (fundamental Vg)).comp rawTopNativeMat2StarCLM432)
  have hL:‖L‖≤‖rawTopColorCoeffCLM432 c‖:=by
    have hleft:=rawTopNativeMat2LeftMulNorm432 (fundamental Vg) (by rw [fund_norm_one])
    have hs:=rawTopNativeMat2StarNorm432
    unfold L
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hleft hs (norm_nonneg rawTopNativeMat2StarCLM432) (by norm_num)) (norm_nonneg _)).trans_eq
      (by ring)
  have hl:=actualOldNativeScalarLineJetBound432 g L w0 (D^2) (sq_nonneg _) hg hG
  let F0:=fun u:ℝ=>L (g (u•w0))
  have he(u:ℝ):F0 u=f (u+s):=by
    unfold F0 g f Q L U
    change colorCoeff (fundamental Vg*star (fundamental (rawPredictor432 G
      (actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 U0 (s•w0)) (u•w0))
        a b hδQsmall.le e))) c=_
    rw [actualOldNativeSameDirectionInsertionAdd432,fund_mul,fund_inv]
  have hh:=actualOldNativeScalarLineJetShift432 f F0 s (‖L‖*D^2*‖w0‖^2) he hl.1 hl.2
  refine ⟨hh.1,hh.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sq_nonneg _)) (sq_nonneg _)),?_⟩
  have hG1:‖iteratedFDeriv ℝ 1 g 0‖≤D:=by
    simpa only [g,ContinuousLinearMap.id_apply,one_mul,pow_one] using hVal.2 1 (by decide)
  have hA:=actualOldNativeVectorLineDerivativePrice432 g w0 D
    (hg.of_le (by norm_num)) hG1
  let A0:=fderiv ℝ g 0 w0
  have hA0:HasDerivAt (fun u:ℝ=>g (u•w0)) A0 ((fun u:ℝ=>u-s) s):=by
    change HasDerivAt (fun u:ℝ=>g (u•w0)) A0 (s-s)
    rw [sub_self]
    exact hA.1
  have hsfun:HasDerivAt (fun u:ℝ=>u-s) 1 s:=by simpa using (hasDerivAt_id s).sub_const s
  have hcomp:=HasDerivAt.scomp (h:=fun u:ℝ=>u-s) s hA0 hsfun
  have heQ:(fun u:ℝ=>g ((u-s)•w0))=(fun u:ℝ=>fundamental (Q u)):=by
    funext u
    unfold g U Q
    rw [actualOldNativeSameDirectionInsertionAdd432,sub_add_cancel]
  refine ⟨A0,?_,hA.2⟩
  rw [←heQ]
  simpa only [one_smul,Function.comp_def] using hcomp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawPredictorArcValueJet432
