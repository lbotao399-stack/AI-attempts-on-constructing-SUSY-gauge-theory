import XuGap.CompleteContinuity
import XuGap.CompleteBounds

/-!
# Partition function in the physical mass interval

The argument compares real densities on the entire configuration
space. It includes zero by the original massless normalization.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def massWeight (U : r.gaugeConfig) := gaugeDensity r.beta U * (vacuum U m).re

def normalizer : ℝ := ∫ U, massWeight r m U ∂linkMeasure r.geometry.n

theorem density_continuous : Continuous (massWeight r m) := by
  simpa only [Function.comp_def,massWeight,Complex.re_ofReal_mul,field_empty] using
    Complex.continuous_re.comp (fixed_field r m 1)

theorem density_integrable : Integrable (massWeight r m) (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (density_continuous r m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {m s : ℝ} (h : 0 ≤ m) (h' : m ≤ 1)
include h h'

theorem normalizer_cast :
    (normalizer r m : ℂ) = denominator (n := r.geometry.n) r.beta m := by
  rw [normalizer,← integral_complex_ofReal,denominator]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  by_cases g : gaugeDensity r.beta U = 0
  · simp [massWeight,g]
  simp only [massWeight,Complex.ofReal_mul,vacuum_polynomial r.geometry.even g h h',
    Complex.ofReal_re]

theorem normalizer_mono (hs : 0 ≤ s) (hs' : s ≤ m) : normalizer r s ≤ normalizer r m := by
  apply integral_mono (density_integrable r _) (density_integrable r _)
  intro U
  by_cases g : gaugeDensity r.beta U = 0
  · simp only [massWeight,g,zero_mul,le_refl]
  rw [massWeight,massWeight,vacuum_polynomial r.geometry.even g hs (hs'.trans h'),
    vacuum_polynomial r.geometry.even g h h',Complex.ofReal_re,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (moment_mono _ _ r.geometry.even g hs hs')
    (density_nonneg _ _)

theorem normalizer_start : partition r ≤ normalizer r m :=
  normalizer_mono r h h' le_rfl h

theorem normalizer_positive : 0 < normalizer r m :=
  (partition_pos r).trans_le (normalizer_start r h h')

theorem unit_expectation :
    expectation (n := r.geometry.n) r.beta m 0 (fun _ j => Fin.elim0 j) = 1 := by
  apply expectation_empty
  rw [← normalizer_cast r h h',Complex.ofReal_ne_zero]
  exact (normalizer_positive r h h').ne'

#print axioms XuGap.OriginalMeasure.Occupied.Mass.massWeight
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalizer
#print axioms XuGap.OriginalMeasure.Occupied.Mass.density_continuous
#print axioms XuGap.OriginalMeasure.Occupied.Mass.density_integrable
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalizer_cast
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalizer_mono
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalizer_start
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalizer_positive
#print axioms XuGap.OriginalMeasure.Occupied.Mass.unit_expectation

end XuGap.OriginalMeasure.Occupied.Mass
