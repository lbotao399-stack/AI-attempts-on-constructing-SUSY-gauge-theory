import ChargeLimit.GLIntegrands

/-! The massive infrared finite part has an integrable tail with two extra powers of momentum. -/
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

lemma soft_inside (hp : Estimates (profile i j) C) (hx : ‖x‖ < 1) :
    |soft i j x| ≤ C := by
  have ht := hp.uniform _ (origin_chart zero_lt_one x)
  rw [soft,tailTerm,if_neg hx.not_ge,sub_zero,cap,
    show radius 1 x = 1 by rw [radius,inv_one,max_eq_left hx.le],one_pow,div_one]
  exact ht

lemma soft_outside (e : i ≠ j) (hp : Estimates (profile i j) C) (hx : 1 ≤ ‖x‖) :
    |soft i j x| ≤ C/‖x‖^6 := by
  have hn := zero_lt_one.trans_le hx
  have hv := unit_norm hn.ne'
  have hm : ‖x‖⁻¹ ∈ Icc 0 1 := ⟨by positivity,inv_le_one_of_one_le₀ hx⟩
  have hg := hp.mass (chart_axis hv hm) hv
  have hh : profile i j (0,0,unitDir x) = leading i j (unitDir x) := coefficient_limit e hv
  have hr : radius 1 x = ‖x‖ := by rw [radius,inv_one,max_eq_right hx]
  rw [soft,cap,tailTerm,if_pos hx,← leading_eq _ _ hn.ne',← hh,rel,one_mul,ray,hr]
  change |profile i j (0,‖x‖⁻¹,unitDir x)/‖x‖^4 - _| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hn 4)]
  exact (div_le_div_of_nonneg_right hg (by positivity)).trans_eq (by field_simp)

lemma density_meas (i j : Fin 4) : Measurable (density i j) := by
  unfold density coord Annulus.mixed radial
  fun_prop

lemma soft_meas (i j : Fin 4) : Measurable (soft i j) :=
  (cap_cont (regular i j)).measurable.sub
    (Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (density_meas i j) measurable_const)

end ChargeLimit.VectorLoop
