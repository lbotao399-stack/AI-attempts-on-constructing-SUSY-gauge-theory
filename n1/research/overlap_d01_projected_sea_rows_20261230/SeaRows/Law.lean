import SeaRows.Sea
import XuGap.ActualU2ChargeOrientation
import XuGap.ActualU1ResidualStageDec30

/-! The positive sea on the repository's original product of link Haar measures.
The orientation and nonzero denominator are derived at each finite residual stage. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

open MeasureTheory ActualU2VacuumSign ActualU2ChargeOrientation
variable (s : ActualU1ResidualStage)

abbrev Field (s : ActualU1ResidualStage) := s.reference.gaugeConfig

def sea (s : ActualU1ResidualStage) (U : Field s) : ℝ :=
  gaugeDensity s.reference.beta U * (vacuum U s.mass).re

theorem stage_active (hs : 0 < s.rho) {U : Field s}
    (hu : gaugeDensity s.reference.beta U ≠ 0) :
    Active s.reference.beta U s.mass :=
  ⟨hu,residual_mass_pos s hs,s.mass_le_one⟩

theorem oriented (hs : 0 < s.rho) (U : Field s)
    (hu : gaugeDensity s.reference.beta U ≠ 0) : 0 < (vacuum U s.mass).re :=
  actual_pointwise_massive_positive s.reference.geometry s.reference.beta U hu s.mass
    (residual_mass_pos s hs) s.mass_le_one

theorem sea_nonneg (hs : 0 < s.rho) (U : Field s) : 0 ≤ sea s U := by
  unfold sea
  by_cases hu : gaugeDensity s.reference.beta U = 0
  · rw [hu,zero_mul]
  exact mul_nonneg (gauge_density_nonnegative _ _) (oriented s hs U hu).le

theorem sea_active (hs : 0 < s.rho) {U : Field s} (hu : sea s U ≠ 0) :
    Active s.reference.beta U s.mass :=
  stage_active s hs (left_ne_zero_of_mul hu)

theorem stage_positive (hs : 0 < s.rho) : 0 < s.Z.re :=
  actual_residual_denominator_positive _ _ (gauge_density_nonnegative _) (oriented s hs)
    (identityConfig _) (identity_gauge_positive _)

theorem stage_real : s.Z.im = 0 :=
  actual_residual_denominator_real _ _ (fun U hu => vacuum_im_zero _ U hu _)

theorem stage_empty (hs : 0 < s.rho) : s.read 0 (fun _ j => Fin.elim0 j) = 1 := by
  apply residual_empty_read
  intro t
  have h := stage_positive s hs
  rw [t,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem sea_continuous : Continuous (sea s) := by
  have t := Complex.continuous_re.comp
    (actual_weighted_residual_vacuum_continuous (n:=s.reference.geometry.n)
      s.reference.beta s.mass)
  simpa only [Function.comp_def,Complex.re_ofReal_mul,sea] using t

theorem sea_integrable : Integrable (sea s) (linkMeasure s.reference.geometry.n) := by
  have t := Complex.reCLM.integrable_comp (residual_vacuum_integrable s)
  change Integrable (fun U : Field s =>
    ((gaugeDensity s.reference.beta U : ℂ) * vacuum U s.mass).re) _ at t
  simpa only [Complex.re_ofReal_mul,sea] using t

theorem sea_total : ∫ U, sea s U ∂linkMeasure s.reference.geometry.n = s.Z.re := by
  change _ = Complex.reCLM (∫ U : Field s,
    (gaugeDensity s.reference.beta U : ℂ) * vacuum U s.mass ∂linkMeasure s.reference.geometry.n)
  rw [← Complex.reCLM.integral_comp_comm (residual_vacuum_integrable s)]
  apply integral_congr_ae
  filter_upwards with U
  exact (Complex.re_ofReal_mul _ _).symm

#print axioms XuGap.SeaRows.Field
#print axioms XuGap.SeaRows.sea
#print axioms XuGap.SeaRows.stage_active
#print axioms XuGap.SeaRows.oriented
#print axioms XuGap.SeaRows.sea_nonneg
#print axioms XuGap.SeaRows.sea_active
#print axioms XuGap.SeaRows.stage_positive
#print axioms XuGap.SeaRows.stage_real
#print axioms XuGap.SeaRows.stage_empty
#print axioms XuGap.SeaRows.sea_continuous
#print axioms XuGap.SeaRows.sea_integrable
#print axioms XuGap.SeaRows.sea_total

end XuGap.SeaRows
