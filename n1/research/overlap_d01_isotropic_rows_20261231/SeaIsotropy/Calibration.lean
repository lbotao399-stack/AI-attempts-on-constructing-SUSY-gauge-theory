import SeaIsotropy.Euclidean

/-! The energy calibration uses the same Haar field and the original massive Pfaffian. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
open SeaRatio
open SeaMoment
open SeaLocal
variable (r : FixedRegulator) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def energy (r : FixedRegulator) (t : ℝ) (f : Row r.geometry.n) (U : r.gaugeConfig) : ℝ :=
  density r t U * work U t (dual f)

include ht hu

theorem field_energy (f : Row r.geometry.n) :
    (fun U => sea (tuned r t ht hu) U * power U (tuned r t ht hu).mass f) =
    fun U => t * energy r t f U := by
  funext U
  rw [tuned_density,mass_eq,energy]
  by_cases e : gaugeDensity r.beta U = 0
  · simp [density,e]
  rw [from_power (show Active r.beta U t from ⟨e,ht,hu⟩)]
  ring

theorem energy_integrable (f : Row r.geometry.n) :
    Integrable (energy r t f) (linkMeasure r.geometry.n) := by
  have a := power_integrable (tuned_rho r t ht hu) (f:=fun _ => f) continuous_const
  rw [field_energy] at a
  simpa only [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using a.const_mul t⁻¹

theorem integrate_energy (f : Row r.geometry.n) (j : Slot r.geometry.n) :
    (∫ U, energy r t f U ∂linkMeasure r.geometry.n) = ‖col f‖^2 * ledger r t j := by
  have a := fixed_price (tuned_rho r t ht hu) j f
  have e : budget (tuned r t ht hu) (fun _ => f) =
      t * (∫ U, energy r t f U ∂linkMeasure r.geometry.n) / SeaZero.volume r t := by
    rw [budget,bracket,field_energy,tuned_volume]
    exact congrArg (fun z : ℝ => z / SeaZero.volume r t)
      (integral_const_mul (μ:=linkMeasure r.geometry.n) t (energy r t f))
  rw [e,price_ledger,
    ← mul_div_assoc,div_left_inj' (normalizer r ht hu).ne'] at a
  apply mul_left_cancel₀ ht.ne'
  rw [a]
  ring

#print axioms XuGap.SeaIsotropy.energy
#print axioms XuGap.SeaIsotropy.field_energy
#print axioms XuGap.SeaIsotropy.energy_integrable
#print axioms XuGap.SeaIsotropy.integrate_energy

end XuGap.SeaIsotropy
