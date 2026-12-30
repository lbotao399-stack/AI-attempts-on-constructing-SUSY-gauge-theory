import XuGap.ForwardLaw
import XuGap.RetainedFlags

/-!
# The physical vacuum probability on the full record

Weight the law once at the bare link configuration. No conditioning
on a positive empty coefficient at a single configuration is needed.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {S : Type} [MeasurableSpace S] (r : XuGap.ActualU1FiniteRegulator)
    (H : Law r.geometry.n S) (m : ℝ)

def vacuumDensity (w : S) : ℝ≥0∞ := ENNReal.ofReal (positiveRead r m [] [] (H.bare w))

def sea : Measure S := H.μ.withDensity (vacuumDensity r H m)

theorem vacuum_measurable : Measurable (vacuumDensity r H m) :=
  ((positive_continuous r m [] []).measurable.comp H.measurable).ennreal_ofReal

variable {m} (hm : 0 ≤ m) (hm' : m ≤ 1)
include hm hm'

theorem sea_apply (E : Set S) (he : MeasurableSet E) :
    sea r H m E = ENNReal.ofReal (∫ w in E, positiveRead r m [] [] (H.bare w) ∂H.μ) := by
  haveI := H.probability
  rw [sea,withDensity_apply _ he]
  exact (ofReal_integral_eq_lintegral_ofReal
    (void_integrable r H.μ H.measurable m).integrableOn
    (Filter.Eventually.of_forall fun w => positive_sign r [] hm hm' [] (H.bare w))).symm

theorem sea_probability : IsProbabilityMeasure (sea r H m) := by
  constructor
  rw [sea_apply r H hm hm' _ MeasurableSet.univ,setIntegral_univ,
    void_integral r H.μ H.measurable hm hm' H.projection,ENNReal.ofReal_one]

theorem sea_bare :
    (sea r H m).map H.bare =
      sea r (Law.start r.geometry.n) m := by
  ext E hE
  rw [Measure.map_apply H.measurable hE,sea_apply r H hm hm' _ (H.measurable hE),
    void_project r H.μ H.measurable hm hm' H.projection E hE,
    sea_apply r _ hm hm' _ hE]
  simp only [Law.start,id_eq,no_slots r hm hm']

theorem sea_real (E : Set S) (he : MeasurableSet E) :
    (sea r H m).real E = ∫ w in E, positiveRead r m [] [] (H.bare w) ∂H.μ := by
  rw [measureReal_def,sea_apply r H hm hm' _ he,ENNReal.toReal_ofReal]
  exact integral_nonneg fun w => positive_sign r [] hm hm' [] (H.bare w)

#print axioms XuGap.Forward.vacuumDensity
#print axioms XuGap.Forward.sea
#print axioms XuGap.Forward.vacuum_measurable
#print axioms XuGap.Forward.sea_apply
#print axioms XuGap.Forward.sea_probability
#print axioms XuGap.Forward.sea_bare
#print axioms XuGap.Forward.sea_real

end XuGap.Forward
