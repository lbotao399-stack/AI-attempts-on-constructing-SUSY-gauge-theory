import XuGap.ForwardSuffix
import XuGap.ForwardComplete

/-!
# Raw and repair draws as exact contractions on bounded scalar tests

Only the measurable conditional table is needed to reduce a suffix.
It may depend on all the retained state.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {X V : Type} [MeasurableSpace X] [MeasurableSpace V]

theorem suffix_draw (ν : Measure V) [IsProbabilityMeasure ν] :
    Suffix (fun μ : Measure X => μ.prod ν) := by
  refine ⟨fun μ hμ => by infer_instance,?_⟩
  intro f M hf hb
  obtain ⟨hg,hc⟩ := right_bounded ν hf hb
  exact ⟨_,hg,hc,fun μ _ => integral_prod _ (bounded_integral (μ.prod ν) hf hb)⟩

def densityStep (ν : Measure V) (b : X × V → ℝ≥0∞) (μ : Measure X) : Measure (X × V) :=
  (μ.prod ν).withDensity b

variable (ν : Measure V) [SFinite ν] {b : X × V → ℝ≥0∞} (hb : Measurable b)
    (hu : ∀ x, (∫⁻ v, b (x,v) ∂ν) = 1) (ht : ∀ p, b p < ∞)

include hb hu

theorem density_finite (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (densityStep ν b μ) := by
  have h : (densityStep ν b μ).map Prod.fst = μ := append_density_marginal μ ν b hb hu
  have hi := congrArg (fun mu' : Measure X => mu' Set.univ) h
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at hi
  exact ⟨hi.trans_lt (measure_lt_top μ _)⟩

include ht

theorem density_suffix : Suffix (densityStep ν b) := by
  refine ⟨fun μ _ => density_finite ν hb hu μ,?_⟩
  intro f M hf hc
  let g := fun z => (b z).toReal • f z
  have hg : Measurable g := hb.ennreal_toReal.smul hf
  refine ⟨fun x => ∫ v, g (x,v) ∂ν,
    (hg.stronglyMeasurable.integral_prod_right').measurable,?_,?_⟩
  · intro x
    haveI : IsProbabilityMeasure (ν.withDensity fun v => b (x,v)) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hu]
    have he : Measurable (fun v => b (x,v)) := hb.comp (measurable_const.prodMk measurable_id)
    have hi := integral_withDensity_eq_integral_toReal_smul (μ := ν) he
      (Filter.Eventually.of_forall fun v => ht (x,v)) (fun v => f (x,v))
    change ‖∫ v, (b (x,v)).toReal • f (x,v) ∂ν‖ ≤ M
    rw [← hi]
    exact (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun v => hc (x,v))).trans
      (by rw [measureReal_univ_eq_one,mul_one])
  · intro μ hμ
    haveI := density_finite ν hb hu μ
    have he : ∀ᵐ z ∂μ.prod ν, b z < ∞ := Filter.Eventually.of_forall ht
    have hi := (integrable_withDensity_iff_integrable_smul' hb he).mp
      (bounded_integral (densityStep ν b μ) hf hc)
    rw [densityStep,integral_withDensity_eq_integral_toReal_smul hb he]
    exact integral_prod _ hi

#print axioms XuGap.Forward.suffix_draw
#print axioms XuGap.Forward.densityStep
#print axioms XuGap.Forward.density_finite
#print axioms XuGap.Forward.density_suffix

end XuGap.Forward
