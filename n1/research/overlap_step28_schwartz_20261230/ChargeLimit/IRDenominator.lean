import ChargeLimit.IRMesh

/-! The exact lattice momentum factor in conventional Wilson units. -/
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

def fractionOf (N : ℕ+) := Real.sinc (Real.pi / N.val) ^ 2
def scale := 2 * Real.pi ^ 4

lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma fraction_bounds (n : 4 ≤ N.val) :
    1/4 ≤ fractionOf N ∧ fractionOf N ≤ 1 ∧ 1 - fractionOf N ≤ Real.pi / N.val := by
  let x := Real.pi / N.val
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  have hx : 0 < x := by exact div_pos Real.pi_pos (by linarith)
  have hu : x ≤ 1 := div_le_one_of_le₀ (Real.pi_lt_four.le.trans hn) (by linarith)
  have ht := Real.sin_ge_sub_cube hx.le
  rw [← times] at ht
  have hl : 1 - x^2 / 6 ≤ Real.sinc x := by
    apply le_of_mul_le_mul_left _ hx
    nlinarith
  have hs : 1/2 ≤ Real.sinc x := by nlinarith
  have hv := Real.sinc_le_one x
  change 1/4 ≤ Real.sinc x ^ 2 ∧ Real.sinc x ^ 2 ≤ 1 ∧ 1 - Real.sinc x ^ 2 ≤ x
  constructor
  · nlinarith
  constructor <;> nlinarith [sq_nonneg (Real.sinc x - 1)]

lemma cost_scaled (N : ℕ+) :
    mesh N ^ 2 * Screening.wilsonCost N = scale * fractionOf N := by
  have hn : (N.val:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [Screening.wilsonCost,Screening.latticeSq,mesh,
    show 2 * Real.pi / N.val / 2 = Real.pi / N.val by ring,← times,scale,fractionOf]
  field_simp
  ring

lemma log_error (n : 4 ≤ N.val) :
    0 ≤ (1 - fractionOf N) * Real.log N.val ∧
    (1 - fractionOf N) * Real.log N.val ≤ Real.pi := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hl := Real.log_nonneg hn
  have he := fraction_bounds n
  constructor
  · exact mul_nonneg (sub_nonneg.mpr he.2.1) hl
  apply le_trans _ (div_mul_cancel₀ Real.pi (by linarith : (N.val:ℝ) ≠ 0)).le
  have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < (N.val:ℝ))
  exact mul_le_mul he.2.2 (by linarith) hl (by positivity)

end ChargeLimit.Infrared
