import ChargeLimit.JointRelative

/-! Normalize the integrated comparison along a ray with a bounded but varying velocity. -/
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

open Chart.Coordinates (total_smul total_norm total_nonneg)

lemma ray_error {A : Tree.Links N} {t K C : ℝ}
    (ht : t ≠ 0) (hc : 0 < C) (ha : Forest.mass A ≤ R)
    (h : |Laplace.rate β c (Tree.lift (t • A) 1) - Tree.effective (t • A)/4| ≤
      K * (m N:ℝ) / β + C * ‖t • A‖ * Forest.mass (t • A)) :
    |Laplace.rate β c (Tree.lift A t) / t^2 - Tree.effective A/4| ≤
      K * ((m N:ℝ) / (β*t^2)) + C * (|t| * (R+1)) * R := by
  have hr := (total_nonneg A).trans ha
  have hn : ‖A‖ ≤ R+1 := by linarith only [total_norm A,ha,sq_nonneg (‖A‖-1),hr]
  have hp := sq_pos_of_ne_zero ht
  rw [ray,effective_smul,total_smul,norm_smul,Real.norm_eq_abs] at h
  have ho : C * (|t| * ‖A‖) * Forest.mass A ≤ C * (|t| * (R+1)) * R := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hc.le) ha (total_nonneg A) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl ho)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
  rw [show t^2 * (Tree.effective A/4) = t^2 * Tree.effective A / 4 by ring]
  refine h.trans (le_of_eq ?_)
  rw [mul_add,div_mul_eq_div_div,← mul_assoc (t^2) K,mul_comm (t^2) K,mul_assoc K,
    mul_div_cancel₀ _ hp.ne']
  ring

end ChargeLimit.Gibbs
