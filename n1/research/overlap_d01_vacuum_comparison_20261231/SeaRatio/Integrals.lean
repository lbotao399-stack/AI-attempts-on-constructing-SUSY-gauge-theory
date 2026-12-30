import SeaRatio.Window

/-! The two weights in the original gauge integral at every positive node. -/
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

def density (t : ℝ) (U : r.gaugeConfig) : ℝ :=
  gaugeDensity r.beta U * (vacuum U t).re

def bins (t : ℝ) (E : Set ℝ) (U : r.gaugeConfig) : ℝ :=
  density r t U * inside U t E

def readings (t : ℝ) : Measure ℝ :=
  if a : 0 < t ∧ t ≤ 1 then law (tuned r t a.1 a.2) else endpoint r

def slots := 8 * (Fintype.card (Slot r.geometry.n) : ℝ)

theorem slots_pos : 0 < slots r := by unfold slots; positivity

theorem mass_eq (ht : 0 < t) (hu : t ≤ 1) : (tuned r t ht hu).mass = t :=
  mul_div_cancel₀ _ r.spacing_pos.ne'

theorem tuned_volume (ht : 0 < t) (hu : t ≤ 1) :
    (tuned r t ht hu).Z.re = SeaZero.volume r t := by
  rw [ActualU1ResidualStage.Z,mass_eq]
  rfl

theorem tuned_density (ht : 0 < t) (hu : t ≤ 1) :
    sea (tuned r t ht hu) = density r t := by
  funext U
  rw [sea,mass_eq]
  rfl

theorem normalizer (ht : 0 < t) (hu : t ≤ 1) : 0 < SeaZero.volume r t :=
  (tuned_volume r ht hu) ▸ stage_positive _ (tuned_rho r t ht hu)

theorem density_integrable (ht : 0 < t) (hu : t ≤ 1) :
    Integrable (density r t) (linkMeasure r.geometry.n) := by
  rw [← tuned_density r ht hu]
  exact sea_integrable _

theorem density_total (ht : 0 < t) (hu : t ≤ 1) :
    ∫ U, density r t U ∂linkMeasure r.geometry.n = SeaZero.volume r t := by
  rw [← tuned_density r ht hu,← tuned_volume r ht hu]
  exact sea_total (tuned r t ht hu)

theorem bins_integrable (ht : 0 < t) (hu : t ≤ 1) {E : Set ℝ} (he : MeasurableSet E) :
    Integrable (bins r t E) (linkMeasure r.geometry.n) := by
  have a := inside_integrable (tuned_rho r t ht hu) he
  rw [tuned_density,mass_eq] at a
  exact a

theorem bins_total (ht : 0 < t) (hu : t ≤ 1) {E : Set ℝ} (he : MeasurableSet E) :
    (∫ U, bins r t E U ∂linkMeasure r.geometry.n) =
      slots r * (SeaZero.volume r t * (readings r t).real E) := by
  have a := event_mass (tuned_rho r t ht hu) he
  rw [tuned_density,mass_eq,SeaFilter.scale,tuned_volume,mul_assoc] at a
  rw [readings,dif_pos ⟨ht,hu⟩,Measure.real,law_apply (tuned_rho r t ht hu) he,
    ENNReal.toReal_ofReal (weight_nonneg (tuned_rho r t ht hu) he)]
  exact a

#print axioms XuGap.SeaRatio.density
#print axioms XuGap.SeaRatio.bins
#print axioms XuGap.SeaRatio.readings
#print axioms XuGap.SeaRatio.slots
#print axioms XuGap.SeaRatio.slots_pos
#print axioms XuGap.SeaRatio.mass_eq
#print axioms XuGap.SeaRatio.tuned_volume
#print axioms XuGap.SeaRatio.tuned_density
#print axioms XuGap.SeaRatio.normalizer
#print axioms XuGap.SeaRatio.density_integrable
#print axioms XuGap.SeaRatio.density_total
#print axioms XuGap.SeaRatio.bins_integrable
#print axioms XuGap.SeaRatio.bins_total

end XuGap.SeaRatio
