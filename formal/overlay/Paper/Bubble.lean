import Mathlib

/-! # Even transverse subtraction in November §121

Use units of the loop radius and divide out the color trace.
The formula after subtraction is regular at zero wave number. -/

namespace Paper.Wave
noncomputable section

/-- Product of the two shifted denominators, with t = q/r. -/
def denominator (x t : ℝ) := (1+4*t^2)^2-16*t^2*x^2

theorem denominator_bounds {x t : ℝ} (hx : x^2 ≤ 1) (ht : t^2 ≤ 1/16) :
    9/16 ≤ denominator x t ∧ denominator x t ≤ 25/16 ∧
    |denominator x t-1| ≤ 9*t^2 := by
  have a := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hx)
  have b := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)
  have c := sq_nonneg (t*x)
  have h : 9/16 ≤ (1-4*t^2)^2 := by nlinarith [sq_nonneg (t^2-1/16)]
  have k : (1+4*t^2)^2 ≤ 25/16 := by nlinarith
  unfold denominator
  exact ⟨by nlinarith,by nlinarith,abs_le.mpr ⟨by nlinarith [sq_nonneg t],by nlinarith⟩⟩

/-- A single signed transfer, without the cosine and sine weights.
The longitudinal argument z equals y, and the transverse one is zero. -/
def bubble (x y z t : ℝ) := 32*(y^2+t^2+2*z*t)/(1+4*t^2+4*x*t)

lemma even (x y z t : ℝ) (d : denominator x t ≠ 0) :
    bubble x y z t + bubble x y z (-t) =
      64*((y^2+t^2)*(1+4*t^2)-8*z*x*t^2)/denominator x t := by
  have e : denominator x t=(1+4*t^2+4*x*t)*(1+4*t^2+4*x*(-t)) := by
    unfold denominator
    ring
  rw [e] at d
  have a := left_ne_zero_of_mul d
  have b := right_ne_zero_of_mul d
  simp only [bubble,neg_sq,e]
  rw [div_add_div _ _ a b]
  congr 1
  ring

def subtracted (x y t : ℝ) :=
  16*((y^2+t^2)*(1+4*t^2))*(x^2-y^2)/(denominator x t*denominator y t) +
    8*y^2/denominator y t

theorem cancellation {x y t : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1)
    (ht : t^2 ≤ 1/16) (h : t≠0) :
    (bubble x y 0 t + bubble x y 0 (-t) -
      (bubble y y y t + bubble y y y (-t))) / (64*t^2) = subtracted x y t := by
  have a : denominator x t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds hx ht).1)
  have b : denominator y t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds hy ht).1)
  rw [even _ _ _ _ a,even _ _ _ _ b,subtracted]
  field_simp
  unfold denominator
  ring

theorem angular (x y : ℝ) :
    subtracted x y 0 = 16*y^2*x^2-16*y^4+8*y^2 := by
  rw [subtracted,denominator,denominator]
  ring

end
end Paper.Wave
