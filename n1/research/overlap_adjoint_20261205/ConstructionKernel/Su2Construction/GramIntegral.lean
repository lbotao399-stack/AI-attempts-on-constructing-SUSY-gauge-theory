import Su2Construction.GramInterval
import Su2Construction.Normalization

/-! Cancellation of the integrated vacuum is uniform on every measurable
flag. The same bound controls the integral of the absolute integrand. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero

variable (r : FixedRegulator) (m μ : ℝ)

theorem integrate_mass (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C) (S : Set r.gaugeConfig)
    (F : r.gaugeConfig → ℂ) (h : ∀ U, ‖F U‖ ≤ massWeight r m U * C) :
    (∫ U in S, ‖F U / denominator (n := r.geometry.n) r.beta m‖ ∂linkMeasure r.geometry.n) ≤ C ∧
    ‖∫ U in S, F U / denominator (n := r.geometry.n) r.beta m ∂linkMeasure r.geometry.n‖ ≤ C := by
  have hz := massZ_pos r m hm
  have hi := ((mass_integrable r m).mul_const C).div_const (massZ r m)
  have hb : (∫ U in S, ‖F U / denominator (n := r.geometry.n) r.beta m‖
      ∂linkMeasure r.geometry.n) ≤ C := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hi.restrict (Eventually.of_forall fun U => ?_)).trans ?_
    · dsimp only
      rw [norm_div,← massZ_cast,Complex.norm_of_nonneg hz.le]
      exact div_le_div_of_nonneg_right (h U) hz.le
    · refine (setIntegral_le_integral hi (Eventually.of_forall fun U =>
        div_nonneg (mul_nonneg (nonnegative_mass_weight r m hm U) hC) hz.le)).trans_eq ?_
      rw [integral_div,integral_mul_const,← massZ_eq,mul_div_cancel_left₀ _ hz.ne']
  exact ⟨hb,(norm_integral_le_integral_norm _).trans hb⟩

theorem gram_dominate (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (U : r.gaugeConfig) {k : ℕ} (f : Fin k → r.slots → ℂ) (c : ℂ)
    {C : ℝ} (h : gaugeDensity r.beta U ≠ 0 → ‖c‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)) ≤ C) :
    ‖c * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k f)‖ ≤ massWeight r m U * C := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha,massWeight]
  have he : massWeight r m U = ‖(gaugeDensity r.beta U : ℂ)‖ * ‖vacuum U m‖ := by
    rw [← norm_mul,← mass_cast,Complex.norm_of_nonneg (nonnegative_mass_weight r m (hp.trans_le hm) U)]
  rw [norm_mul,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (interval_word r U m μ ha hp ht hm f) (norm_nonneg _))
      (norm_nonneg _)) ?_
  rw [he]
  exact le_trans (le_of_eq (by ring : ‖c‖ * (‖(gaugeDensity r.beta U : ℂ)‖ *
    (‖vacuum U m‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)))) =
    ‖(gaugeDensity r.beta U : ℂ)‖ * ‖vacuum U m‖ *
      (‖c‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)))))
    (mul_le_mul_of_nonneg_left (h ha) (by positivity))

theorem gram_measured (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ U, gaugeDensity r.beta U ≠ 0 →
      ‖c U‖ * ∏ j, (Real.sqrt μ⁻¹ * len (q.rows U j)) ≤ C) :
    (∫ U in S, ‖c U * coefficient r m q U‖ ∂linkMeasure r.geometry.n) ≤ C ∧
    ‖measured r m q c S‖ ≤ C := by
  simp only [measured,coefficient,← mul_div_assoc]
  exact integrate_mass r m (hp.trans_le hm) hC S _ fun U =>
    gram_dominate r m μ hp ht hm U (q.rows U) (c U) (h U)

end XuGap.Su2Construction
end
