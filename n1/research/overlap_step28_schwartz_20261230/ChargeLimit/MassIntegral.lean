import ChargeLimit.MassPartition
import ChargeLimit.MassLetters

/-! A bound on the normalized expectation of arbitrary link-dependent
polynomials by the ratio at mass t² and the price 1/t. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
variable {O : GaugeField (N*2) → Grassmann N} {t b : ℝ}

lemma allowed (ht : 0 < t) (hl : t ≤ 1) : t^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by nlinarith⟩

lemma pointwise (hc : IsCutoff c) (ht : 0 < t) (hl : t ≤ 1)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b t⁻¹) (U : GaugeField (N*2)) :
    ‖weighted β c O U / massIntegral N‖ ≤ marginal β c (t^2) U * b := by
  by_cases hu : wilsonWeight β c U = 0
  · simp [weighted,marginal,hu]
  have hv := (wilsonFamily N β hc).regular U hu
  have hw := (wilsonFamily N β hc).nonneg U
  change 0 ≤ wilsonWeight β c U at hw
  rw [weighted,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
    marginal,mul_assoc]
  exact mul_le_mul_of_nonneg_left (compare_reading _ _ hv ht hl (h U hu)) hw

theorem numerator (hc : IsCutoff c) (ht : 0 < t) (hl : t ≤ 1)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b t⁻¹) :
    ‖latticeIntegral β c O / massIntegral N‖ ≤ partition N β c (t^2) * b := by
  change ‖(∫ U, weighted β c O U ∂gaugeMeasure (N*2)) / massIntegral N‖ ≤ _
  rw [← integral_div,partition,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_marginal N β hc (allowed ht hl)).mul_const b)
    (Eventually.of_forall (pointwise hc ht hl h))

theorem normalized (hc : IsCutoff c) (ht : 0 < t) (hl : t ≤ 1)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b t⁻¹) :
    ‖expectation β c O‖ ≤ ratio N β c (t^2) * b := by
  have hp := (comparison N β hc).1
  rw [expectation,vacuum_eq N β hc]
  change ‖latticeIntegral β c O / ((fermionic N β c : ℂ) * massIntegral N)‖ ≤ _
  rw [mul_comm (↑(fermionic N β c) : ℂ),← div_div]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,ratio,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (numerator hc ht hl h) hp.le

end ChargeLimit.MassBound
