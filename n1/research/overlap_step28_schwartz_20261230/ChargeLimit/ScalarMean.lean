import ChargeLimit.ScalarDensity
import ChargeLimit.ScalarChoice

/-! The finitely many numbers in the coefficient comparison are
literal massless expectations of the powers of the integrated scalar. -/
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

def mean (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (j : ℕ) :=
  (∫ U, term β κ j U ∂gaugeMeasure (N*2)) / fermionic N β κ

def cost (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (q : ℕ) :=
  cap q * ∑ j ∈ Finset.range (q+2), mean N β κ j

theorem mean_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j : ℕ) :
    0 ≤ mean N β κ j :=
  div_nonneg (integral_nonneg (term_nonneg _ hc _)) (Minor.comparison N β hc).1.le

theorem cost_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (q : ℕ) :
    0 ≤ cost N β κ q :=
  mul_nonneg (cap_pos _).le (Finset.sum_nonneg fun _ _ => mean_nonneg _ _ hc _)

theorem measure (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j : ℕ) :
    (mean N β κ j : ℂ) = expectation β κ (fun _ => moment N j) := by
  rw [mean,Complex.ofReal_div,← integral_complex_ofReal,expectation,Contact.vacuum_eq N β hc]
  change _ = latticeIntegral β κ _ / ((fermionic N β κ:ℂ) * massIntegral N)
  rw [mul_comm (↑(fermionic N β κ):ℂ),← div_div]
  apply congrArg (· / _)
  rw [latticeIntegral,← integral_div]
  exact integral_congr_ae (Eventually.of_forall (term_eq β hc j))

theorem mean_zero (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    mean N β κ 0 = 1 := by
  apply Complex.ofReal_injective
  rw [measure N β hc,moment_zero,expectation,div_self (Finite.denominator_ne β hc),Complex.ofReal_one]

end ChargeLimit.ScalarMass
