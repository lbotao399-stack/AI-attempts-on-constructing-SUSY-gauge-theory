import ResidualLaw.SeaOrder
import XuGap.ActualU2OriginalDenominator

/-! Use the original positive product Haar density and the original
ordered Pfaffian at the same mass as the numerator. -/
noncomputable section
open MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2GaugeMass
  ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
set_option maxHeartbeats 2200000
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n

theorem sea_integrable (t : ℝ) :
    Integrable (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) * vacuum U t) μ := by
  simpa only [fieldWord_empty] using actual_weighted_word_integrable r.beta t 0
    (fun (_ : r.gaugeConfig) (j : Fin 0) => Fin.elim0 j) continuous_const
    (fun U h => actual_slack_admitted r.beta U h)

theorem sea_real (t : ℝ) : (Z t).im = 0 := by
  change Complex.imCLM (∫ U : r.gaugeConfig, (gaugeDensity r.beta U : ℂ) * vacuum U t ∂μ) = 0
  rw [← Complex.imCLM.integral_comp_comm (sea_integrable r t)]
  have eq (U : r.gaugeConfig) : Complex.imCLM ((gaugeDensity r.beta U : ℂ) * vacuum U t) = 0 := by
    change ((gaugeDensity r.beta U : ℂ) * vacuum U t).im = 0
    rw [Complex.im_ofReal_mul]
    rcases eq_or_ne (gaugeDensity r.beta U) 0 with h|h
    · rw [h,zero_mul]
    · rw [vacuum_im_zero r.beta U h t,mul_zero]
  simp_rw [eq]
  exact integral_zero _ _

theorem sea_order {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (Z s).re ≤ (Z t).re := by
  change Complex.reCLM (Z s) ≤ Complex.reCLM (Z t)
  unfold denominator
  rw [← Complex.reCLM.integral_comp_comm (sea_integrable r s),
    ← Complex.reCLM.integral_comp_comm (sea_integrable r t)]
  apply integral_mono (Complex.reCLM.integrable_comp (sea_integrable r s))
    (Complex.reCLM.integrable_comp (sea_integrable r t))
  intro U
  change ((gaugeDensity r.beta U : ℂ) * vacuum U s).re ≤
    ((gaugeDensity r.beta U : ℂ) * vacuum U t).re
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rcases eq_or_ne (gaugeDensity r.beta U) 0 with h|h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (sea_vacuum_mono r.geometry r.beta U h hs hst ht)
      (gauge_density_nonnegative r.beta U)

theorem sea_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (actualU1VacuumDenominator r).re ∧
      (actualU1VacuumDenominator r).re ≤ (Z t).re :=
  ⟨actualU2_original_denominator_positive r,sea_order r le_rfl ht ht1⟩

theorem sea_nonzero {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Z t ≠ 0 := by
  obtain ⟨a,b⟩ := sea_lower r ht ht1
  intro eq
  exact (a.trans_le b).ne' (congrArg Complex.re eq)

theorem sea_abs {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : ‖Z t‖ = (Z t).re := by
  obtain ⟨a,b⟩ := sea_lower r ht ht1
  have e : ((Z t).re : ℂ) = Z t := Complex.ext rfl (sea_real r t).symm
  exact (congrArg norm e).symm.trans (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a.trans_le b)])

theorem sea_empty {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    expectation (n:=r.geometry.n) r.beta t 0 (fun _ j => Fin.elim0 j) = 1 :=
  expectation_empty r.beta t (sea_nonzero r ht ht1)

#print axioms XuGap.sea_integrable
#print axioms XuGap.sea_real
#print axioms XuGap.sea_order
#print axioms XuGap.sea_lower
#print axioms XuGap.sea_nonzero
#print axioms XuGap.sea_abs
#print axioms XuGap.sea_empty
end XuGap
