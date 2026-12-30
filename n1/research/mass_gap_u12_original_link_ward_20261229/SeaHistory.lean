import XuGap.SeaSupport
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Auxiliary histories over the original link law

An auxiliary history has its own measurable space and a link map.
The only marginal assumption is the original Haar law before the
sea weight. All subsequent rows may depend on the full history.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

structure History (n : ℕ) [NeZero n] (Ω : Type) [MeasurableSpace Ω] where
  base : Measure Ω
  link : Ω → Config n
  measurable : Measurable link
  haar : base.map link = linkMeasure n

def literal (n : ℕ) [NeZero n] : History n (Config n) :=
  ⟨linkMeasure n,id,measurable_id,Measure.map_id⟩

variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    (D : History n Ω) (β m : ℝ) (e : Even n) (hm : 0 < m)

def History.tilt : Measure Ω :=
  D.base.withDensity fun z => ENNReal.ofReal (weightAt β m (D.link z))

theorem literal_tilt : (literal n).tilt β m = probability n β m := rfl

include e

theorem History.project : (D.tilt β m).map D.link = probability n β m := by
  have hw := (weight_cont β m e).measurable.ennreal_ofReal
  ext s hs
  rw [tilt,probability,Measure.map_apply D.measurable hs,
    withDensity_apply _ (D.measurable hs),withDensity_apply _ hs,← D.haar,
    setLIntegral_map hs hw D.measurable]

theorem History.support : ∀ᵐ z ∂D.tilt β m, gaugeDensity β (D.link z) ≠ 0 := by
  have h := admitted β m e
  rw [← D.project β m e] at h
  exact ae_of_ae_map D.measurable.aemeasurable h

include hm

theorem History.prob : IsProbabilityMeasure (D.tilt β m) := by
  letI := normalized β m e hm
  have h : probability n β m Set.univ = 1 := measure_univ
  rw [← D.project β m e,Measure.map_apply D.measurable MeasurableSet.univ,
    Set.preimage_univ] at h
  exact ⟨h⟩

theorem History.average (g : Ω → ℂ) :
    (∫ z, g z ∂D.tilt β m) =
      (∫ z, (gaugeDensity β (D.link z):ℂ) * vacuum (D.link z) m * g z ∂D.base) /
        denominator (n := n) β m := by
  have hw : Measurable (fun z => weightAt β m (D.link z)) :=
    (weight_cont β m e).measurable.comp D.measurable
  rw [tilt,integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g,
    ← total_cast β m e,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_sign β m e hm _),Complex.real_smul,weightAt,
    Complex.ofReal_div,density_cast β m e,div_mul_eq_mul_div]

theorem History.original (g F : Ω → ℂ)
    (h : ∀ z, gaugeDensity β (D.link z) ≠ 0 → F z = vacuum (D.link z) m * g z) :
    (∫ z, (gaugeDensity β (D.link z):ℂ)*F z ∂D.base) / denominator (n:=n) β m =
      ∫ z, g z ∂D.tilt β m := by
  rw [D.average β m e hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  by_cases ha : gaugeDensity β (D.link z) = 0
  · simp [ha]
  · simp only [h z ha,mul_assoc]

#print axioms XuGap.Measured.Sea.History
#print axioms XuGap.Measured.Sea.literal
#print axioms XuGap.Measured.Sea.History.tilt
#print axioms XuGap.Measured.Sea.literal_tilt
#print axioms XuGap.Measured.Sea.History.project
#print axioms XuGap.Measured.Sea.History.support
#print axioms XuGap.Measured.Sea.History.prob
#print axioms XuGap.Measured.Sea.History.average
#print axioms XuGap.Measured.Sea.History.original

end XuGap.Measured.Sea
