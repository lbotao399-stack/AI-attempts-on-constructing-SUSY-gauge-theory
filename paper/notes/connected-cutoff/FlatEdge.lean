import FlatGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The first holonomy branch point

The temporal square root has its zero at
1 + (1 + 2 ∑ qᵢ qⱼ)/(2 ∑ qᵢ), with qᵢ = 1 - cos pᵢ.
We prove its minimum over the enclosing box and a strict sign
for the numerator at every minimizer.
-/
namespace Paper.Reflection
open Real

theorem flat_edge_interval {N : ℝ} (hN : 4 ≤ N) :
    0 < 1 - Real.cos (π/N) ∧ 1 - Real.cos (π/N) ≤ 1/3 := by
  have hn : 0 < N := by linarith
  have h : π/N ≤ π/4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN
  have hx : π/N ≤ π := by linarith only [h,Real.pi_pos]
  have hz := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hx
    (div_pos Real.pi_pos hn)
  rw [Real.cos_zero] at hz
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hn).le
    (by linarith only [Real.pi_pos] : π/4 ≤ π) h
  rw [Real.cos_pi_div_four] at hc
  have hl : (4:ℝ)/3 < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  constructor <;> linarith

private theorem flat_edge_polynomial {v a b c : ℝ}
    (h0 : 0 ≤ v) (h1 : v ≤ 1/3)
    (ha : v ≤ a) (ha' : a ≤ 2-v) (hb : v ≤ b) (hb' : b ≤ 2-v)
    (hc : v ≤ c) (hc' : c ≤ 2-v) :
    0 ≤ (1-6*v^2)*(2+v-(a+b+c)) +
      (4+2*v)*((a-v)*(b-v)+(b-v)*(c-v)+(c-v)*(a-v)) := by
  have hd : 0 < 1-6*v^2 := by nlinarith
  have hl : 0 < 2-2*v := by linarith
  have he : 0 < (4+2*v)*(2-2*v)-(1-6*v^2) := by nlinarith
  have ht := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)))
      (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha))
  refine nonneg_of_mul_nonneg_right ?_ (pow_pos hl 2)
  have hh := mul_nonneg hd.le (add_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')) (sub_nonneg.mpr hc'))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sub_nonneg.mpr hc)))
  have hh' := mul_nonneg (mul_nonneg hl.le he.le) ht
  linarith only [hh,hh']

theorem flat_edge_minimum {v a b c : ℝ}
    (h0 : 0 < v) (h1 : v ≤ 1/3)
    (ha : v ≤ a) (ha' : a ≤ 2-v) (hb : v ≤ b) (hb' : b ≤ 2-v)
    (hc : v ≤ c) (hc' : c ≤ 2-v) :
    let x := 1+(1+8*v-2*v^2)/(4+2*v)
    let y := 1+(1+2*(a*b+b*c+c*a))/(2*(a+b+c))
    x ≤ y ∧ (x = y → x < a+b+c) := by
  intro x y
  have hs : 0 < 2*(a+b+c) := by linarith
  have hw : 0 < 4+2*v := by positivity
  have hp := flat_edge_polynomial h0.le h1 ha ha' hb hb' hc hc'
  have hd : 0 < 1-6*v^2 := by nlinarith
  constructor
  · apply add_le_add_right
    apply (div_le_div_iff₀ hw hs).mpr
    linarith only [hp]
  · intro e
    have hlt : x < 2+v := by
      unfold x
      rw [← lt_sub_iff_add_lt',div_lt_iff₀ hw]
      nlinarith [sq_nonneg (2*v-1/2)]
    refine hlt.trans_le (le_of_not_gt fun h => ?_)
    have hf := mul_pos hd (sub_pos.mpr h)
    have hg := mul_nonneg hw.le
      (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
        (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)))
        (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)))
    have he := (div_eq_div_iff hw.ne' hs.ne').mp (add_left_cancel e)
    linarith only [he,hf,hg]

theorem flat_edge_attained (v : ℝ) :
    1+(1+2*((2-v)*v+v*v+v*(2-v)))/(2*((2-v)+v+v)) =
      1+(1+8*v-2*v^2)/(4+2*v) := by
  ring_nf

end Paper.Reflection
