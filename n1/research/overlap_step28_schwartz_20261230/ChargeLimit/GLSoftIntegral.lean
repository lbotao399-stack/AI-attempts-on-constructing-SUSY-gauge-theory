import ChargeLimit.GLTail
import ChargeLimit.GLHardIntegral

/-! The massive finite part has a whole-space integral, with a quantitative error from restriction to the actual cube. -/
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

theorem soft_integral (e : i ≠ j) (hp : Estimates (profile i j) C) (hL : 1 ≤ L) :
    |(∫ x in zone, scaled L (soft i j) x) - (∫ x, soft i j x)| ≤ C/L * size := by
  have hl := zero_lt_one.trans_le hL
  have hi := scaled_int (soft_int e hp) hl
  have hd := integral_add_compl zone_meas hi
  rw [scaled_integral hl] at hd
  rw [← hd,sub_add_cancel_left,abs_neg]
  exact major_cost zone_meas.compl (div_nonneg hp.pos.le hl.le)
    fun _ hx => tail_bound e hp hL hx

lemma edge_int (i j : Fin 4) : IntegrableOn (edge i j) zone := by
  have hs : MeasurableSet {x : Space | 1 < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hi : IntegrableOn (density i j) (zone ∩ {x | 1 < ‖x‖}) :=
    (density_int i j (2*Real.pi)).mono_set fun x hx =>
      ⟨(show 1 < ‖x‖ from hx.2).le,zone_radius hx.1⟩
  change IntegrableOn ({x : Space | 1 < ‖x‖}.indicator (density i j)) zone
  rw [IntegrableOn,integrable_indicator_iff hs,IntegrableOn,Measure.restrict_restrict hs,inter_comm]
  exact hi

end ChargeLimit.VectorLoop
