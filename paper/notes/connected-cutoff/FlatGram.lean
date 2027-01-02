import FlatHolonomy

/-! # Strict Gram sign for the two flat overlap spectra

This module proves the scalar inequalities after reduction to the three
Wilson eigenspaces. The matrix and gauge-orbit calculations are separate.
-/
namespace Paper.Reflection
open Real

private theorem flat_root_lower {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (h : s * b^2 < a^2) : b < a / Real.sqrt s := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hs)]
  have hp : 0 ≤ b * Real.sqrt s := by positivity
  have hx : (b * Real.sqrt s)^2 < a^2 := by
    rw [mul_pow,Real.sq_sqrt hs.le,mul_comm]
    exact h
  nlinarith only [hx,ha,hp]

theorem flat_gram_gap :
    ((1 + 3 / Real.sqrt 13)/2)^2 <
      ((1 + 2 / Real.sqrt 7)/2)*((1 + 4 / Real.sqrt 19)/2) := by
  have h7 : (351:ℝ)/400 < (1+2/Real.sqrt 7)/2 := by
    linarith only [flat_root_lower (s:=7) (a:=2) (b:=151/200) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
  have h19 : (1917:ℝ)/2000 < (1+4/Real.sqrt 19)/2 := by
    linarith only [flat_root_lower (s:=19) (a:=4) (b:=917/1000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
  have h13 : (1+3/Real.sqrt 13)/2 < 11/12 := by
    have h : 3/Real.sqrt 13 < 5/6 := by
      rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 13)]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),Real.sqrt_nonneg 13]
    linarith only [h]
  calc
    _ < ((11:ℝ)/12)^2 := pow_lt_pow_left₀ h13 (by positivity) (by decide)
    _ < (351:ℝ)/400 * (1917/2000) := by norm_num
    _ < _ := (mul_lt_mul_of_pos_right h7 (by norm_num : (0:ℝ) < 1917/2000)).trans
      (mul_lt_mul_of_pos_left h19 (by positivity))

theorem flat_gram_direction (w x y z : ℝ) (hw : 0 < w) (hy : 0 < y)
    (h : y^2 < x*z) :
    w * y^48 + w * y^48 - w * (x*y*z)^16 - w * (x*y*z)^16 < 0 := by
  have ht : y^3 < x*y*z := by
    exact (show y^3 = y^2*y by ring).trans_lt
      ((mul_lt_mul_of_pos_right h hy).trans_eq (by ring))
  have hv := pow_lt_pow_left₀ ht (by positivity) (by decide : (16:ℕ) ≠ 0)
  rw [← pow_mul] at hv
  norm_num at hv
  linarith only [mul_lt_mul_of_pos_left hv hw]

theorem flat_vacuum_negative (w : ℝ) (hw : 0 < w) :
    let x := (1+2/Real.sqrt 7)/2
    let y := (1+3/Real.sqrt 13)/2
    let z := (1+4/Real.sqrt 19)/2
    w*y^48 + w*y^48 - w*(x*y*z)^16 - w*(x*y*z)^16 < 0 :=
  flat_gram_direction w _ _ _ hw (by positivity) flat_gram_gap

end Paper.Reflection
