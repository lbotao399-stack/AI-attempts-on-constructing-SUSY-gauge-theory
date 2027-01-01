import ChargeLimit.CurvatureDensity

/-! Integrate the centered response without ever conditioning on a
topological sector, and calibrate it against the literal measurement. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Curvature
open ScalarMass (term source matrix pairsCount Priced term_nonneg term_integrable)
open Neutral (reading)
open Contact (weighted)
open Finite (IndexWindow)
open Minor (fermionic)
variable {N : ℕ+} {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {j : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

lemma integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    Integrable (response (N:=N) β κ) (gaugeMeasure (N*2)) :=
  (Neutral.integrable N β hc).sub ((term_integrable N β hc 0).const_mul _)

theorem measure (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (∫ U, response β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ =
      ‖reading N β κ‖ := by
  have hp := div_nonneg (integral_nonneg (μ:=gaugeMeasure (N*2)) (response_nonneg β hc hw))
    (Minor.comparison N β hc).1.le
  have he : (∫ U, response β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ =
      Neutral.coefficient N β κ - Neutral.second (pairsCount N) := by
    unfold response
    rw [integral_sub (Neutral.integrable N β hc)
      ((term_integrable N β hc 0).const_mul _),integral_const_mul,sub_div,mul_div_assoc]
    change Neutral.coefficient _ _ _ - _ * ScalarMass.mean N β κ 0 = _
    rw [ScalarMass.mean_zero N β hc,mul_one]
  rw [Neutral.reading_eq β hc hw,Complex.norm_real,Real.norm_eq_abs,← he,abs_of_nonneg hp]

theorem pay (hc : IsCutoff κ) {f : GaugeField (N*2) → ℝ}
    (hf : Integrable f (gaugeMeasure (N*2)))
    (he : ∀ U, ‖weighted β κ O U / massIntegral N‖ ≤ f U * b) :
    ‖expectation β κ O‖ ≤ ((∫ U, f U ∂gaugeMeasure (N*2)) / fermionic N β κ) * b := by
  have hp := (Minor.comparison N β hc).1
  rw [expectation,Contact.vacuum_eq N β hc]
  change ‖latticeIntegral β κ O / ((fermionic N β κ : ℂ) * massIntegral N)‖ ≤ _
  rw [mul_comm (↑(fermionic N β κ) : ℂ),← div_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [latticeIntegral,← integral_div,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.mul_const b) (Eventually.of_forall he)

end ChargeLimit.Curvature
