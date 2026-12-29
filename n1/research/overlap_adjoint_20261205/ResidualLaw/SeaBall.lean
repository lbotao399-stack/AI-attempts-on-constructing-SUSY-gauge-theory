import ResidualLaw.SeaUniform

/-! Absolute variation for the two normalized original laws. Both
integrals are over the same probability Haar measure. The estimates
are insensitive to any change of rows outside the gauge support. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n

variable {k : ℕ}
local notation "Row" => r.gaugeConfig → Fin k → r.slots → ℂ

theorem sea_density_integral (t : ℝ) (f : Row) :
    (∫ U, sea_density r t U (f U) ∂μ) = expectation r.beta t k f := by
  unfold sea_density
  rw [integral_div]
  rfl

theorem sea_density_integrable (t : ℝ) (f g : Row) (hg : Continuous g)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → f U = g U) :
    Integrable (fun U => sea_density r t U (f U)) μ :=
  (actual_weighted_word_integrable_on_support r.beta t k f g hg h
    (actual_slack_admitted r.beta)).div_const _

theorem sea_ball (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), |t| < δ → ∀ f g : Row,
      (∀ U, gaugeDensity r.beta U ≠ 0 → ‖f U‖ ≤ K ∧ ‖g U - f U‖ < δ) →
      Integrable (fun U => sea_density r 0 U (f U)) μ →
      Integrable (fun U => sea_density r t U (g U)) μ →
      ‖expectation r.beta t k g - actualU1SourceFunctional r ⟨k,f⟩‖ ≤
        (∫ U, ‖sea_density r t U (g U) - sea_density r 0 U (f U)‖ ∂μ) ∧
      (∫ U, ‖sea_density r t U (g U) - sea_density r 0 U (f U)‖ ∂μ) < ε := by
  letI : IsProbabilityMeasure μ := by unfold linkMeasure; infer_instance
  obtain ⟨δ,hδ,hd⟩ := sea_uniform r k K (half_pos he)
  refine ⟨δ,hδ,fun t ht f g hfg hf hg => ?_⟩
  change ‖expectation r.beta t k g - expectation r.beta 0 k f‖ ≤ _ ∧ _
  rw [← sea_density_integral,← sea_density_integral,← integral_sub hg hf]
  refine ⟨norm_integral_le_integral_norm _,lt_of_le_of_lt ?_ (half_lt_self he)⟩
  have hb : ∀ U : r.gaugeConfig,
      ‖sea_density r t U (g U) - sea_density r 0 U (f U)‖ ≤ ε / 2 := by
    intro U
    by_cases h : gaugeDensity r.beta U = 0
    · simpa [sea_density,h] using (half_pos he).le
    · exact (hd t ht U _ _ (hfg U h).1 (hfg U h).2).le
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Pi.sub_apply] using
    integral_mono (hg.sub hf).norm (integrable_const (ε/2)) hb

#print axioms XuGap.sea_density_integral
#print axioms XuGap.sea_density_integrable
#print axioms XuGap.sea_ball
end XuGap
