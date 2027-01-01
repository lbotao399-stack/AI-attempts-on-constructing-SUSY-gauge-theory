import ChargeLimit.GLFiniteParts

/-! Exact Haar dilation and quantitative control of the part of the infrared integral outside the dilated cube. -/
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

def scaled (L : ℝ) (f : Space → ℝ) (x : Space) := L^4 * f (L • x)

lemma scaled_int {f : Space → ℝ} (hf : Integrable f) (hL : 0 < L) :
    Integrable (scaled L f) :=
  (hf.comp_smul hL.ne').const_mul _

lemma scaled_integral (hL : 0 < L) (f : Space → ℝ) :
    (∫ x, scaled L f x) = ∫ x, f x := by
  unfold scaled
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=hL.le),
    Annulus.finrank,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero 4 hL.ne')]

lemma tail_bound (e : i ≠ j) (hp : Estimates (profile i j) C)
    (hL : 1 ≤ L) (hx : x ∉ zone) :
    |scaled L (soft i j) x| ≤ C/L * major x := by
  have hn : 1 < ‖x‖ := lt_of_not_ge fun h => hx (zone_ball h)
  have hl := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans hn
  have hy : 1 ≤ ‖L • x‖ := (dilated_norm hl x).symm ▸ one_le_mul_of_one_le_of_one_le hL hn.le
  have hg := (soft_outside e hp hy).trans
    (div_le_div_of_nonneg_left hp.pos.le (by positivity) (pow_le_pow_right₀ hy
      (by decide : 5 ≤ 6)))
  rw [scaled,abs_mul,abs_of_pos (pow_pos hl 4),major_outside hn.le]
  apply (mul_le_mul_of_nonneg_left hg (pow_pos hl 4).le).trans_eq
  rw [dilated_norm hl]
  field_simp

lemma major_cost {f : Space → ℝ} {S : Set Space} (hS : MeasurableSet S) (hC : 0 ≤ C)
    (hb : ∀ x ∈ S, |f x| ≤ C * major x) :
    |∫ x in S, f x| ≤ C * ∫ x, major x := by
  have hi := major_int.const_mul C
  rw [← Real.norm_eq_abs,← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s:=S) hi
    (Eventually.of_forall fun x => mul_nonneg hC (major_nn x)))
  refine norm_integral_le_of_norm_le hi.integrableOn ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

end ChargeLimit.VectorLoop
