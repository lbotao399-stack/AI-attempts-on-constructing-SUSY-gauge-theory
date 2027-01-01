import ActualOldNativeRawLocalTreeGaugeIntegral432
import ActualOldNativeRawReverseLikelihoodGauge432
import ActualOldNativeRawReverseLikelihoodBorel432
import ActualOldNativeRawLocalTreePredictorInvariant432
/-! Exact fixed-tag physical-key weighted raw predictor integral on the
actual tree-fixed slice. Any extra physical density is explicitly
assumed Borel and invariant under this actual tree gauge alone; the actual likelihood and predictor
themselves have those properties natively, including failed tags.
No interchange with a moving-field normalized law is asserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open MeasureTheory
open scoped BigOperators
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
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (w:Config N.val→ℂ)(f:Config M.val→ℂ)
variable (tag:Site M.val→FrameOrder)
local instance : Fintype (RawLocalFreeEdge432 step hNM tag):=Fintype.ofFinite _

def actualOldNativeFixedTagRawWeightRead432(U:Config N.val):ℂ:=
  w U*((∏l:Site M.val×Option (Fin 4),actualOldNativeRawReverseLikelihood432 G U a b l):ℂ)*
    f (rawPredictor432 G U a b hδQ)

theorem actualOldNativeFixedTagRawWeightReadBorel432
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hw:Measurable w)(hf:Measurable f):
    Measurable (actualOldNativeFixedTagRawWeightRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ w f):=by
  unfold actualOldNativeFixedTagRawWeightRead432
  have hl:Measurable (fun U:Config N.val=>∏l:Site M.val×Option (Fin 4),(actualOldNativeRawReverseLikelihood432 G U a b l:ℂ)):=
    Finset.measurable_prod _ (fun l _=>Complex.continuous_ofReal.measurable.comp
      (actualOldNativeRawReverseLikelihoodBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδF hF l))
  have hF':δF≤actualOldNativeRawBorelUniformThreshold432:=hF
  have hQ:=actualOldNativeRawPredictorUniformBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ hδF hF'
  exact (hw.mul hl).mul (hf.comp hQ)

theorem actualOldNativeFixedTagRawWeightReadTreeInvariant432
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hw:∀U:Config N.val,w (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)=w U)(U:Config N.val):
    actualOldNativeFixedTagRawWeightRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ w f
      (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)=
    actualOldNativeFixedTagRawWeightRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ w f U:=by
  unfold actualOldNativeFixedTagRawWeightRead432
  rw [hw U,actualOldNativeRawLocalTreePredictorInvariant432 (hNM:=hNM) T axialDecode member decode δF δQ Cn tag U a b hδQ hδF hF]
  simp_rw [actualOldNativeRawReverseLikelihoodGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U a b hδQ hδF hF]

theorem actualOldNativeRawLocalFillFreeBorel432:
    Measurable (actualOldRawLocalFillFree432 step hNM tag):=by
  apply measurable_pi_lambda
  intro e
  by_cases h:¬actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true
  · simpa [actualOldRawLocalFillFree432,h] using measurable_pi_apply (⟨e,h⟩:RawLocalFreeEdge432 step hNM tag)
  · simp [actualOldRawLocalFillFree432,h]

theorem actualOldNativeFixedTagRawWeightReadIntegral432
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hwM:Measurable w)(hf:Measurable f)
    (hw:∀U:Config N.val,w (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)=w U):
    let F:=actualOldNativeFixedTagRawWeightRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ w f
    (∫ U,F U ∂linkMeasure N.val)=
      ∫ v,F (actualOldRawLocalFillFree432 step hNM tag v) ∂actualOldRawLocalFreeMeasure432 step hNM tag:=by
  intro F
  refine actualOldRawLocalGaugeFreeIntegral432 step hNM tag F ?_ ?_
  · exact ((actualOldNativeFixedTagRawWeightReadBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ
      w f hδF hF hwM hf).comp (actualOldNativeRawLocalFillFreeBorel432 (step:=step) (hNM:=hNM) tag)).aestronglyMeasurable
  · intro U
    exact (actualOldNativeFixedTagRawWeightReadTreeInvariant432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      a b hδQ w f tag hδF hF hw U).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedTagRawWeightReadBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedTagRawWeightReadTreeInvariant432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedTagRawWeightReadIntegral432
