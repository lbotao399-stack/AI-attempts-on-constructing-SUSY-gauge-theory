import ChargeLimit.ScalarMean
import ChargeLimit.ScalarEnvelope

/-! The original normalized reading is controlled by finitely many
ordinary massless scalar readings, of order at most q+1. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

open MeasureTheory Filter
open Contact (weighted)
open Minor (fermionic)
open Finite (MatrixZ letters)
variable {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

lemma integrate (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (q : ℕ) :
    (∫ U, envelope β κ q U ∂gaugeMeasure (N*2)) / fermionic N β κ =
      cost N β κ q := by
  unfold envelope cost mean
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => term_integrable N β hc j),
    mul_div_assoc,Finset.sum_div]

theorem numerator (hc : IsCutoff κ) (hb : 0 ≤ b)
    (hy : ∀ U, wilsonWeight β κ U ≠ 0 → Priced q (O U) b) :
    ‖latticeIntegral β κ O / massIntegral N‖ ≤
      (∫ U, envelope β κ q U ∂gaugeMeasure (N*2)) * b := by
  change ‖(∫ U, weighted β κ O U ∂gaugeMeasure (N*2)) / massIntegral N‖ ≤ _
  rw [← integral_div,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable N β hc q).mul_const b)
    (Eventually.of_forall (pointwise hc hb hy))

theorem normalized (hc : IsCutoff κ) (hb : 0 ≤ b)
    (hy : ∀ U, wilsonWeight β κ U ≠ 0 → Priced q (O U) b) :
    ‖expectation β κ O‖ ≤ cost N β κ q * b := by
  have hp := (Minor.comparison N β hc).1
  rw [expectation,Contact.vacuum_eq N β hc]
  change ‖latticeIntegral β κ O / ((fermionic N β κ : ℂ) * massIntegral N)‖ ≤ _
  rw [mul_comm (↑(fermionic N β κ) : ℂ),← div_div]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,← integrate N β hc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (numerator hc hb hy) hp.le

end ChargeLimit.ScalarMass
