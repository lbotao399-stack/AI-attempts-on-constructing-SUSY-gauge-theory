import ChargedWave.Coercive

/-! The sharp cost with the same absolute budget for the two diagonal readings and the ordered difference. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open SparseRunning
namespace ChargedWave

theorem upper {a : Readings} {b c B x y : ℝ} (h : Bounds a b c B)
    (p : 0 ≤ x) (q : 0 ≤ y) :
    8 * ‖evaluate a x y‖ ≤ 3 * B * (x^2 + y^2) := by
  have nb : 0 ≤ B := h.bp.le.trans h.size
  let A := (x:ℂ)^2 * a.plus
  let D := (y:ℂ)^2 * a.minus
  let C := (x:ℂ) * y * a.skew
  have eq : 4 * ‖evaluate a x y‖ = ‖A + D + C‖ := by
    simp only [evaluate, norm_div, Complex.norm_ofNat, A, D, C]
    ring
  have s := (norm_add_le (A + D) C).trans (add_le_add (norm_add_le A D) le_rfl)
  have z : ‖A‖ + ‖D‖ + ‖C‖ ≤ x^2 * B + y^2 * B + x*y * B := by
    simp only [A, D, C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p, abs_of_nonneg q]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.p (sq_nonneg x))
      (mul_le_mul_of_nonneg_left h.m (sq_nonneg y))) (mul_le_mul_of_nonneg_left h.s (mul_nonneg p q))
  linarith only [eq, s.trans z, mul_nonneg nb (sq_nonneg (x-y))]

end ChargedWave

#print axioms ChargedWave.upper
