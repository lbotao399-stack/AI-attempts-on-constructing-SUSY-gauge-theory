import ChargeLimit.GibbsUniform

/-! The same single-link mass controls normalization at every small boundary, leaving an extensive logarithmic error. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {hc : IsCutoff c} {t K ε : ℝ}
  (D : Common β ε t K r hc) (H : Estimate β t K r hc V G)

include D H

lemma base_pos : 0 < base β r hc V := by
  have hr := D.radius
  exact mul_pos H.pos (pow_pos (mass_pos hr) _)

lemma density_pos : 0 < TreeHaar.density β c V :=
  (mul_pos (base_pos D H) (Real.exp_pos _)).trans_le H.lower

lemma density_upper :
    TreeHaar.density β c V ≤ base β r hc V * Real.exp (K * (m N:ℝ)) :=
  (plain hc β V G (mul_pos D.slope D.positive).le).trans H.upper

theorem log_estimate :
    |Real.log (TreeHaar.density β c V) -
      (Real.log (peak β hc V) + (m N:ℝ)*Real.log (mass r))| ≤ K * (m N:ℝ) := by
  have hp := base_pos D H
  have hl := Real.log_le_log (mul_pos hp (Real.exp_pos _)) H.lower
  have hu := Real.log_le_log (density_pos D H) (density_upper D H)
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at hl hu
  have he : Real.log (base β r hc V) =
      Real.log (peak β hc V) + (m N:ℝ)*Real.log (mass r) := by
    rw [base,Real.log_mul H.pos.ne' (pow_pos (mass_pos D.radius) _).ne',Real.log_pow]
  rw [← he,abs_le]
  constructor <;> linarith

omit D in
theorem exponential_moment :
    tilt β c V G (t*β) ≤ Real.exp (2*K*(m N:ℝ)) * TreeHaar.density β c V := by
  apply H.upper.trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left H.lower (Real.exp_pos _).le)
  rw [mul_left_comm (Real.exp _),← Real.exp_add]
  congr 2
  ring

end ChargeLimit.Gibbs
