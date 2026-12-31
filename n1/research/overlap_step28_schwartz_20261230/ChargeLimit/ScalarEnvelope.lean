import ChargeLimit.ScalarDensity
import ChargeLimit.ScalarMinor

/-! A pointwise nonnegative majorant built from the same unperturbed
Grassmann law. It also covers singular backgrounds. -/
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

def envelope (β : ℝ) (κ : SU2 → ℝ) (q : ℕ) (U : GaugeField (N*2)) :=
  cap q * ∑ j ∈ Finset.range (q+2), term β κ j U

theorem integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (q : ℕ) :
    Integrable (envelope (N:=N) β κ q) (gaugeMeasure (N*2)) :=
  (integrable_finsetSum _ fun j _ => term_integrable N β hc j).const_mul _

lemma envelope_eq (β : ℝ) (κ : SU2 → ℝ) (q : ℕ) (U : GaugeField (N*2)) :
    envelope β κ q U = wilsonWeight β κ U *
      (cap q * low (source (opposite N) (fermionLinks U)) 1 (q+2)) := by
  simp only [envelope,term,low,one_pow,mul_one,← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem pointwise (hc : IsCutoff κ) (hb : 0 ≤ b)
    (hy : ∀ U, wilsonWeight β κ U ≠ 0 → Priced q (O U) b) (U : GaugeField (N*2)) :
    ‖weighted β κ O U / massIntegral N‖ ≤ envelope β κ q U * b := by
  rw [envelope_eq]
  by_cases hu : wilsonWeight β κ U = 0
  · simp [weighted,hu]
  have hv := (wilsonFamily N β hc).regular U hu
  have hw : 0 ≤ wilsonWeight β κ U := (wilsonFamily N β hc).nonneg U
  rw [weighted,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
    mul_assoc (wilsonWeight β κ U)]
  exact mul_le_mul_of_nonneg_left (fixed (opposite N) hv hb (hy U hu)) hw

end ChargeLimit.ScalarMass
