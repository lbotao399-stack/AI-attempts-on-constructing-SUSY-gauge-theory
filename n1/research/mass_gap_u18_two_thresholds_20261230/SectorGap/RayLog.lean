import SectorGap.PointTests

/-!
# Changing the observation radius by a finite factor

The logarithmic adjustment is common to the tagged entries, including
when the factor tends to a constant other than one.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open SectorGap.Point

def ratio (r x : ℝ) := 1 - Real.log x * (Real.log (1/r))⁻¹

def switch (r x : ℝ) (a : Fin 6) : ℂ :=
  if a.val < 2 then ((ratio r x : ℂ))⁻¹ else 1

theorem cancel {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hz : Real.log (1/r) ≠ 0) (he : ratio r x ≠ 0) :
    (ratio r x : ℂ)⁻¹ * (Real.log (1/(r*x)) : ℂ) = Real.log (1/r) := by
  have t : Real.log (1/(r*x)) = ratio r x * Real.log (1/r) := by
    rw [show 1/(r*x) = (1/r)/x by simp only [div_eq_mul_inv,mul_inv]; ring,
      Real.log_div (by positivity) hx.ne',ratio,sub_mul,mul_assoc,inv_mul_cancel₀ hz,
      mul_one,one_mul]
  rw [t,Complex.ofReal_mul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr he)]

theorem tag_cancel {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hz : Real.log (1/r) ≠ 0) (he : ratio r x ≠ 0) (a : Fin 6) :
    switch r x a * tag (r*x) a = tag r a := by
  fin_cases a
  · exact cancel hr hx hz he
  · exact cancel hr hx hz he
  all_goals exact one_mul _

theorem radius_eq {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hz : Real.log (1/r) ≠ 0) (he : ratio r x ≠ 0) (a b : Fin 6) (z : ℂ) :
    ((x : ℂ)⁻¹ ^ 6 * switch r x a * switch r x b) * (weight (r*x) a b * z) =
      weight r a b * z := by
  rw [weight,weight,Complex.ofReal_mul,mul_pow]
  conv_rhs =>
    rw [← tag_cancel hr hx hz he a,← tag_cancel hr hx hz he b]
  have n : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp
  ring

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.cancel
#print axioms SectorGap.AxisTest.tag_cancel
#print axioms SectorGap.AxisTest.radius_eq
