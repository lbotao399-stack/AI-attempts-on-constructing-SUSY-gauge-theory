import ChargeLimit.ScalarProduct
import ChargeLimit.WardIntegral
import ChargeLimit.MinorPartition

/-! Integrate the nonnegative coefficients at their original orientation.
There is no pointwise division by a fermion vacuum. -/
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

def term (β : ℝ) (κ : SU2 → ℝ) (j : ℕ) (U : GaugeField (N*2)) :=
  wilsonWeight β κ U * (source (opposite N) (fermionLinks U)).coeff j

lemma term_nonneg (β : ℝ) (hc : IsCutoff κ) (j : ℕ) (U : GaugeField (N*2)) :
    0 ≤ term β κ j U := by
  by_cases h : wilsonWeight β κ U = 0
  · simp [term,h]
  have hv := (wilsonFamily N β hc).regular U h
  exact mul_nonneg ((wilsonFamily N β hc).nonneg U) ((balanced _ hv).pos j)

theorem term_eq (β : ℝ) (hc : IsCutoff κ) (j : ℕ) (U : GaugeField (N*2)) :
    (term β κ j U : ℂ) = weighted β κ (fun _ => moment N j) U / massIntegral N := by
  by_cases h : wilsonWeight β κ U = 0
  · simp [term,weighted,h]
  have hv := (wilsonFamily N β hc).regular U h
  rw [term,Complex.ofReal_mul,source_coeff _ hv,weighted,mul_div_assoc]
  rfl

theorem term_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j : ℕ) :
    Integrable (term (N:=N) β κ j) (gaugeMeasure (N*2)) := by
  have h := LatticeWard.readable β hc (O:=fun _ => moment N j) (tame_const _)
  unfold LatticeWard.Readable at h
  refine ((h.div_const (massIntegral N)).re).congr (Eventually.of_forall fun U => ?_)
  change (weighted β κ (fun _ => moment N j) U / massIntegral N).re = _
  rw [← term_eq β hc,Complex.ofReal_re]

end ChargeLimit.ScalarMass
