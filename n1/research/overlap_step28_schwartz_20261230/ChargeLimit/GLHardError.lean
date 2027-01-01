import ChargeLimit.GLHard

/-! One dilation of an integrable majorant controls the whole error of replacing the massive lattice remainder by its massless value. -/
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

lemma Estimates.exterior (hp : Estimates P C) (hL : 1 ≤ L) (hx : x ∈ zone)
    (hh : L⁻¹ ≤ ‖x‖) :
    |approx P L x - hard P x| ≤ C*L^3 * major (L • x) := by
  have hl := zero_lt_one.trans_le hL
  have hn := lt_of_lt_of_le (inv_pos.mpr hl) hh
  have hr : radius L x = ‖x‖ := max_eq_right hh
  have hd : 1 ≤ ‖L • x‖ := by
    rw [dilated_norm hl,mul_comm]
    exact (inv_le_iff_one_le_mul₀ hl).mp hh
  have hg := hp.mixed (point_chart hL hx)
    (by rw [ray,hr]; exact unit_norm hn.ne')
  rw [approx,hard,major_outside hd,dilated_norm hl]
  simp only [rel,ray,hr,unitDir] at hg ⊢
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hn 4)]
  exact (div_le_div_of_nonneg_right hg (by positivity)).trans_eq (by field_simp)

lemma Estimates.hard_error (hp : Estimates P C) (hL : 1 ≤ L) (hx : x ∈ zone)
    (hn : 0 < ‖x‖) :
    |approx P L x - hard P x| ≤ 2*C*L^3 * major (L • x) := by
  have hl := zero_lt_one.trans_le hL
  rcases le_total L⁻¹ ‖x‖ with hh|hh
  · apply (hp.exterior hL hx hh).trans
    rw [mul_assoc 2 C,mul_assoc 2]
    exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg hp.pos.le (by positivity))
      (major_nn _)) (by norm_num)
  have hd : ‖L • x‖ ≤ 1 := by
    rw [dilated_norm hl,← le_inv_mul_iff₀ hl,mul_one]
    exact hh
  have ha := (hp.approx_bound hL hx).trans (div_le_div_of_nonneg_left hp.pos.le
    (by positivity) (pow_le_pow_left₀ hn.le (rad_ge L x) 3))
  rw [major_inside hd,dilated_norm hl]
  exact ((abs_sub _ _).trans (add_le_add ha (hp.hard_bound hx hn))).trans_eq (by field_simp; ring)

end ChargeLimit.VectorLoop
