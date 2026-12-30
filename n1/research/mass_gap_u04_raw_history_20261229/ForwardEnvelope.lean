import XuGap.ForwardOutput

/-!
# Full occupation bounds on a measurable history event
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {S : Type} [MeasurableSpace S] (r : XuGap.ActualU1FiniteRegulator)
    (H : Law r.geometry.n S) (Y : Output r.geometry.n S)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)

include hm hm'

theorem envelope_apply (E : Set S) (he : MeasurableSet E) :
    envelope r H Y m E = ENNReal.ofReal (∫ s in E, fullRead r H Y m s ∂H.μ) := by
  haveI := H.probability
  have hi : Integrable (fullRead r H Y m) H.μ :=
    (full_integrable r H.μ H.measurable Y.good Y.l hm hm').2.2
  rw [envelope,withDensity_apply _ he]
  exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Filter.Eventually.of_forall fun s =>
      positive_sign r (Y.l.map (Y.y s)) hm hm' [] (H.bare s))).symm

theorem envelope_finite : IsFiniteMeasure (envelope r H Y m) := by
  constructor
  rw [envelope_apply r H Y hm hm' _ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem envelope_event (E : Set S) (he : MeasurableSet E) :
    (envelope r H Y m).real E = ∫ s in E, fullRead r H Y m s ∂H.μ := by
  rw [measureReal_def,envelope_apply r H Y hm hm' _ he,ENNReal.toReal_ofReal]
  exact integral_nonneg fun s => positive_sign r (Y.l.map (Y.y s)) hm hm' [] (H.bare s)

theorem retained_event (E : Set S) (he : MeasurableSet E) :
    (sea r H m).real E ≤ ∫ s in E, physicalNorm r H Y m s ∂H.μ ∧
    (∫ s in E, physicalNorm r H Y m s ∂H.μ) ≤ ∫ s in E, insertedNorm r H Y m s ∂H.μ ∧
    (∫ s in E, insertedNorm r H Y m s ∂H.μ) ≤ (envelope r H Y m).real E := by
  haveI := H.probability
  rw [sea_real r H hm hm' E he,envelope_event r H Y hm hm' E he]
  exact (event_chain r H.μ H.measurable Y.good Y.l hm hm' E H.projection).2.2

#print axioms XuGap.Forward.envelope_apply
#print axioms XuGap.Forward.envelope_finite
#print axioms XuGap.Forward.envelope_event
#print axioms XuGap.Forward.retained_event

end XuGap.Forward
