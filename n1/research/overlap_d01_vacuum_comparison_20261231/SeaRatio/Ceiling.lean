import SeaRatio.Limit

/-! A universal total-mass bound and a positive normalizer down to zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
variable (r : FixedRegulator) {t x y : ℝ}

theorem readings_finite (t : ℝ) : IsFiniteMeasure (readings r t) := by
  unfold readings
  split
  · rename_i a; exact finite_law (tuned_rho r t a.1 a.2)
  · exact endpoint_finite r

theorem vol_positive (ht : 0 ≤ t) (hu : t ≤ 1) : 0 < SeaZero.volume r t :=
  (volume_pos r).trans_le (volume_order r le_rfl ht hu)

theorem field_ceiling (ht : 0 < t) (hu : t ≤ 1) (E : Set ℝ) (U : r.gaugeConfig) :
    bins r t E U ≤ density r t U * (slots r * ceiling) := by
  by_cases z : gaugeDensity r.beta U = 0
  · simp [bins,density,z]
  have a : Active r.beta U t := ⟨z,ht,hu⟩
  have p : 0 ≤ density r t U := by
    rw [← tuned_density r ht hu]
    exact sea_nonneg _ (tuned_rho r t ht hu) U
  exact mul_le_mul_of_nonneg_left (window_bounds a r.geometry.lower E).2 p

theorem positive_ceiling (ht : 0 < t) (hu : t ≤ 1) {E : Set ℝ} (he : MeasurableSet E) :
    (readings r t).real E ≤ ceiling := by
  have e := integral_mono (bins_integrable r ht hu he)
    ((density_integrable r ht hu).mul_const (slots r * ceiling)) (field_ceiling r ht hu E)
  change (∫ U, bins r t E U ∂linkMeasure r.geometry.n) ≤
    ∫ U, density r t U * (slots r * ceiling) ∂linkMeasure r.geometry.n at e
  rw [bins_total r ht hu he,integral_mul_const,density_total r ht hu] at e
  apply le_of_mul_le_mul_left _ (mul_pos (slots_pos r) (normalizer r ht hu))
  linarith only [e]

theorem event_ceiling {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {E : Set ℝ} (he : MeasurableSet E) :
    (readings r t).real E ≤ ceiling := by
  rcases ht.eq_or_lt with e|e
  · subst t
    exact le_of_tendsto (reading_tendsto r he)
      (Eventually.of_forall fun j => positive_ceiling r (grid_pos j) (grid_le j) he)
  exact positive_ceiling r e hu he

#print axioms XuGap.SeaRatio.readings_finite
#print axioms XuGap.SeaRatio.vol_positive
#print axioms XuGap.SeaRatio.field_ceiling
#print axioms XuGap.SeaRatio.positive_ceiling
#print axioms XuGap.SeaRatio.event_ceiling

end XuGap.SeaRatio
