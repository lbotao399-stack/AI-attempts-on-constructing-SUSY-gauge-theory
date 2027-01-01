import ChargeLimit.GLSoft
import ChargeLimit.GLHard

/-! Absolute convergence of both finite parts. All null-set exclusions concern just the origin. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma third_integrable (hC : 0 ≤ C) :
    IntegrableOn (fun x : Space => C/‖x‖^3) zone := by
  have hh : LocallyIntegrable (fun x : Space => C/‖x‖^3) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C:=C) (α:=3)
      (by rw [Annulus.finrank]; norm_num) (by rw [Annulus.finrank]; norm_num) ?_
      (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_pos] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg hx.le,div_eq_mul_inv]
    norm_num
  exact hh.integrableOn_isCompact zone_compact

lemma Estimates.hard_int (hp : Estimates P C) : IntegrableOn (hard P) zone := by
  refine Integrable.mono' (third_integrable hp.pos.le) (hard_meas hp.reg) ?_
  filter_upwards [ae_restrict_mem zone_meas,ae_restrict_of_ae ae_pos] with x hx hn
  rw [Real.norm_eq_abs]
  exact hp.hard_bound hx hn

lemma soft_int (e : i ≠ j) (hp : Estimates (profile i j) C) : Integrable (soft i j) := by
  refine (major_int.const_mul C).mono' (soft_meas i j).aestronglyMeasurable ?_
  filter_upwards [ae_pos] with x hx
  rw [Real.norm_eq_abs]
  rcases lt_or_ge ‖x‖ 1 with h|h
  · rw [major_inside h.le,← mul_div_assoc,mul_one]
    exact (soft_inside hp h).trans (le_div_self hp.pos.le (by positivity) (pow_le_one₀ hx.le h.le))
  rw [major_outside h,← mul_div_assoc,mul_one]
  exact (soft_outside e hp h).trans
    (div_le_div_of_nonneg_left hp.pos.le (by positivity) (pow_le_pow_right₀ h (by decide)))

end ChargeLimit.VectorLoop
