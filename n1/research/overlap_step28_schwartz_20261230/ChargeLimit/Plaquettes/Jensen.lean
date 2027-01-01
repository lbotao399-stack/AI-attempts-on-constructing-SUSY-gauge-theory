import ChargeLimit.Plaquettes.Ratio

/-! A logarithmic moment bound in the properly normalized physical law from the exponential tangent inequality. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma jensen (β : ℝ) (hc : IsCutoff c) {F : GaugeField (N*2) → ℝ}
    (hf : Continuous F) (h : mean β c (fun U => Real.exp (F U)) ≤ Real.exp d) :
    mean β c F ≤ d := by
  have hp := (Minor.comparison N β hc).1
  have ht := integrable β hc hf
  have hv := Contact.density_integrable N β hc
  have he := integrable β hc hf.rexp
  have hw (U : GaugeField (N*2)) :
      F U * Contact.density β c U + (1-d)*Contact.density β c U ≤
        Real.exp (-d) * (Real.exp (F U) * Contact.density β c U) := by
    rw [← add_mul,← mul_assoc,← Real.exp_add,show F U+(1-d) = (-d+F U)+1 by ring]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Contact.density_nonneg hc _)
  have hx := integral_mono (ht.add (hv.const_mul (1-d))) (he.const_mul _) hw
  simp only [Pi.add_apply] at hx
  rw [integral_add ht (hv.const_mul (1-d)),integral_const_mul,integral_const_mul] at hx
  rw [mean,div_le_iff₀ hp] at h ⊢
  have hz := mul_le_mul_of_nonneg_left h (Real.exp_pos (-d)).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hz
  unfold Minor.fermionic at hz ⊢
  linarith only [hx,hz]

end ChargeLimit.Plaquettes
