import ChargeLimit.IRSum
import ChargeLimit.IRDenominator

/-! Screening logarithm in the conventional Wilson units, uniformly over all seams. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

def beta := 2 / (3 * Real.pi^2)

lemma beta_pos : 0 < beta := by unfold beta; positivity

lemma beta_eq : scale * beta = Annulus.charge := by
  unfold scale beta Annulus.charge
  have hp := Real.pi_pos.ne'
  field_simp
  ring

lemma normalized (n : 4 ≤ N.val) (cut : Lattice N) (i j : Fin 4) :
    (scale * fractionOf N) * Screening.screening cut i j =
      -(mesh N ^ 2 * Screening.vacuum cut i j) := by
  have hc := (Screening.cost_pos (by omega : 1 < N.val)).ne'
  rw [← cost_scaled,Screening.screening]
  field_simp

lemma compare {X U B : ℝ} (n : 4 ≤ N.val)
    (he : scale * fractionOf N * X = -U)
    (hb : |U + Annulus.charge * Real.log N.val| ≤ B) :
    |X - beta * Real.log N.val| ≤ 4 * (B + Annulus.charge * Real.pi) / scale := by
  have hp := scale_pos
  have hc := Annulus.charge_pos
  have hf := (fraction_bounds n).1
  have hh := log_error n
  have hv : 0 ≤ fractionOf N := by linarith
  have hi : scale * fractionOf N * (X - beta * Real.log N.val) =
      -(U + Annulus.charge * Real.log N.val) +
        Annulus.charge * ((1-fractionOf N) * Real.log N.val) := by
    rw [mul_sub,he,← beta_eq]
    ring
  have bound : (scale/4) * |X - beta * Real.log N.val| ≤ B + Annulus.charge * Real.pi := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show scale/4 ≤ scale * fractionOf N by nlinarith) (abs_nonneg _))
    rw [← abs_of_nonneg (mul_nonneg hp.le hv),← abs_mul,hi]
    refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_of_nonneg (mul_nonneg hc.le hh.1)]
    exact mul_le_mul_of_nonneg_left hh.2 hc.le
  rw [le_div_iff₀ hp]
  linarith

end ChargeLimit.Infrared
