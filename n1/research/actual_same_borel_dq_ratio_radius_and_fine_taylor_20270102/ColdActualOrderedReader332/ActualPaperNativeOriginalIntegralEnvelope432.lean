import ActualPaperNativeOriginalEnvelopeComposition432
import Mathlib.MeasureTheory.Integral.Prod
/-! Fixed geometry bounded measurable kernel integrates to a bounded
measurable section under a probability measure; no fitted rate. -/
namespace Paper
open YM MeasureTheory
noncomputable section
set_option maxHeartbeats 600000
variable {α β E:Type*}[MeasurableSpace α][MeasurableSpace β]
variable [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
theorem actualPaperNativeEnvelopePrecomp432 {γ:Type*}[MeasurableSpace γ]
    (F:α→E)(hF:RG.Envelope F)(g:γ→α)(hg:Measurable g):
    RG.Envelope (F∘g):=by
  obtain ⟨C,hC⟩:=hF.cost
  exact ⟨hF.meas.comp hg,C,fun x=>hC (g x)⟩
theorem actualPaperNativeEnvelopeSection432(F:α×β→E)(hF:RG.Envelope F)(b:β):
    RG.Envelope (fun a=>F (a,b)):=
  actualPaperNativeEnvelopePrecomp432 F hF (fun a=>(a,b)) (measurable_id.prodMk measurable_const)
theorem actualPaperNativeEnvelopeIntegrable432 (F:α→E)(hF:RG.Envelope F)
    (μ:Measure α)[IsFiniteMeasure μ]:Integrable F μ:=by
  obtain ⟨C,hC⟩:=hF.cost
  exact Integrable.of_bound hF.meas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
theorem actualPaperNativeEnvelopeIntegral432 (μ:Measure α)[IsProbabilityMeasure μ]
    (F:α×β→E)(hF:RG.Envelope F):
    RG.Envelope (fun b=>∫a,F (a,b) ∂μ) := by
  obtain ⟨C,hC⟩:=hF.cost
  refine ⟨hF.meas.stronglyMeasurable.integral_prod_left'.measurable,C,?_⟩
  intro b
  have hi:Integrable (fun a=>F (a,b)) μ:=actualPaperNativeEnvelopeIntegrable432 _ (actualPaperNativeEnvelopeSection432 F hF b) μ
  exact (norm_integral_le_integral_norm _).trans (by
    simpa using integral_mono hi.norm (integrable_const C) (fun a=>hC (a,b)))
end
end Paper
#print axioms Paper.actualPaperNativeEnvelopePrecomp432
#print axioms Paper.actualPaperNativeEnvelopeSection432
#print axioms Paper.actualPaperNativeEnvelopeIntegral432

#print axioms Paper.actualPaperNativeEnvelopeIntegrable432
