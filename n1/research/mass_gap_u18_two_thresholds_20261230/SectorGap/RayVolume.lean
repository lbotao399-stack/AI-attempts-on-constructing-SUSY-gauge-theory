import SectorGap.Bumps
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation of one ordered pair

The joint space has real dimension eight. The two unnormalized
dilations in the anomaly probe therefore contribute r^8. After the
r^(-2) factor this leaves the same r^6 as in the point test.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Profiles

abbrev Pair := Fin 2 → E4

theorem dimension : Module.finrank ℝ Pair = 8 := by
  simp [Pair,E4,Module.finrank_pi_fintype]

theorem change (F : Pair → ℂ) (x : Pair) (j : ℕ) (m : ℂ) {r : ℝ} (hr : 0 < r) :
    m^2 * (((r : ℂ)^2)⁻¹ *
      ∫ y : Pair, F y * ∏ k, test j (x k) (r⁻¹ • y k)) =
    ∫ y : Pair, (prod x j y : ℂ) * ((r : ℂ)^6 * m^2 * F (r • y)) := by
  let g := fun y : Pair => (prod x j y : ℂ) * F (r • y)
  have e : (∫ y : Pair, F y * ∏ k, test j (x k) (r⁻¹ • y k)) =
      ∫ y : Pair, g (r⁻¹ • y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [g,smul_inv_smul₀ hr.ne',← product,Pi.smul_apply]
    exact mul_comm _ _
  have v : (∫ y : Pair, (prod x j y : ℂ) * ((r : ℂ)^6 * m^2 * F (r • y))) =
      ((r : ℂ)^6 * m^2) * ∫ y, g y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
  rw [e,v,Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,dimension,
    Complex.real_smul,Complex.ofReal_pow]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.dimension
#print axioms SectorGap.AxisTest.change
