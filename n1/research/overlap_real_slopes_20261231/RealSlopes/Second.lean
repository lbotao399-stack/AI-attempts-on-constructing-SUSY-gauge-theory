import RealSlopes.Density

/-! The central second difference of the real integrand, before the SU(2) integral. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag

namespace RealSlopes

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass MagneticVacuum
open LatticeDag.Periodic
open scoped Matrix

def increment (g : Geometry) (β h : ℝ) (U : Config g.n) : ℝ :=
  (weight g (β+h) U).re + (weight g (β-h) U).re - 2 * (weight g β U).re

theorem increment_eq (g : Geometry) (β h : ℝ) (U : Config g.n) :
    increment g β h U =
      ((Real.exp (h * plaquetteSum U) - 1)^2 / Real.exp (h * plaquetteSum U)) *
        (weight g β U).re := by
  rw [increment, sub_eq_add_neg β h]
  simp only [weight, Complex.re_ofReal_mul, gauge_translate, neg_mul, Real.exp_neg]
  have hpos := (Real.exp_pos (h * plaquetteSum U)).ne'
  field_simp
  ring

theorem increment_nn (g : Geometry) (β h : ℝ) (U : Config g.n) :
    0 ≤ increment g β h U := by
  rw [increment_eq]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Real.exp_pos _).le) (weight_nonneg g β U)

theorem increment_pos (g : Geometry) (β : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < increment g β h (identityConfig g.n) := by
  rw [increment_eq]
  refine mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr ?_)) (Real.exp_pos _)) ?_
  · exact Real.one_lt_exp_iff.mpr (mul_pos hh plaquetteSum_pos)
  · rw [weight, Complex.re_ofReal_mul]
    exact mul_pos (gauge_pos β) (reference_pos g)

end RealSlopes

#print axioms RealSlopes.increment_eq
#print axioms RealSlopes.increment_nn
#print axioms RealSlopes.increment_pos
