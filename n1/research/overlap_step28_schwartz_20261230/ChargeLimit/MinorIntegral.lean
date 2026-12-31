import ChargeLimit.MinorPartition
import ChargeLimit.MinorCover

/-! Integrate absolute bounds with the original gauge and Berezin
conventions. The observable may depend on all fine links. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

variable {O : GaugeField (N*2) → Grassmann N} {b : ℝ}

lemma pointwise (hc : IsCutoff c) (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b)
    (U : GaugeField (N*2)) :
    ‖weighted β c O U / massIntegral N‖ ≤ wilsonWeight β c U * b := by
  by_cases hu : wilsonWeight β c U = 0
  · simp [weighted,hu]
  obtain ⟨ha,hv⟩ := massless_bound (opposite N) _ ((wilsonFamily N β hc).regular U hu)
  have hw := (wilsonFamily N β hc).nonneg U
  change 0 ≤ wilsonWeight β c U at hw
  rw [weighted,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left ((h U hu).bound ha hv) hw

theorem numerator (hc : IsCutoff c) (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b) :
    ‖latticeIntegral β c O / massIntegral N‖ ≤ bosonic N β c * b := by
  change ‖(∫ U, weighted β c O U ∂gaugeMeasure (N*2)) / massIntegral N‖ ≤ _
  rw [← integral_div,bosonic,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((pure_integrable N β hc).mul_const b)
    (Eventually.of_forall (pointwise hc h))

theorem expectation_bound (hc : IsCutoff c)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Cover (O U) b) :
    ‖expectation β c O‖ ≤ loss N β c * b := by
  have hp := (comparison N β hc).1
  rw [expectation,vacuum_eq N β hc]
  change ‖latticeIntegral β c O / ((fermionic N β c : ℂ) * massIntegral N)‖ ≤ _
  rw [mul_comm (↑(fermionic N β c) : ℂ),← div_div]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,loss,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (numerator hc h) hp.le

end ChargeLimit.Minor
