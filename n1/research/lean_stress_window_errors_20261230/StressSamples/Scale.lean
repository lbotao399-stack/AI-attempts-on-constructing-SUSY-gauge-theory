import StressSamples.Average

/-! The volume scale is exact and does not depend on the center. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
open MeasureTheory.Measure

def unitBump : ContDiffBump (0 : E4) := ⟨1,2,by norm_num,by norm_num⟩

def factor : ℝ := (1/2 : ℝ)^4 * ∫ y, unitBump y

theorem factor_pos : 0 < factor :=
  mul_pos (by norm_num) unitBump.integral_pos

theorem scaling (c y : E4) (m : ℕ) :
    bump c m y = unitBump ((width m / 2)⁻¹ • (y - c)) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  have p := (width_pos m).ne'
  have r : width m / (width m / 2) = 2 := by field_simp
  simp only [bump, unitBump, r, div_one, sub_zero, inv_one, one_smul]

theorem one_mass (c : E4) (m : ℕ) :
    (∫ y, bump c m y) = factor * width m ^ 4 := by
  simp_rw [scaling, sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun y => unitBump ((width m / 2)⁻¹ • y)) (-c),
    integral_comp_inv_smul_of_nonneg volume (unitBump : E4 → ℝ) (half_pos (width_pos m)).le]
  have dim : Module.finrank ℝ E4 = 4 := by simp [E4]
  rw [dim, smul_eq_mul, factor]
  ring

theorem mass_scale (x : Points k) (m : ℕ) :
    mass x m = factor ^ k * width m ^ (4*k) := by
  simp_rw [mass_eq, one_mass]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul]

theorem mass_limit (x : Points k) (hk : 0 < k) :
    Tendsto (mass x) atTop (𝓝 0) := by
  have h := (width_zero.pow (4*k)).const_mul (factor ^ k)
  rw [zero_pow (by positivity : 4*k ≠ 0), mul_zero] at h
  exact h.congr fun m => (mass_scale x m).symm

theorem unit_row (x : Points k) (m : ℕ) :
    integralRow (fun _ => 1) x m = (mass x m : ℂ) := by
  simp only [integralRow, smear, product_eq, one_mul, integral_complex_ofReal, mass, weight]

#print axioms StressSamples.unitBump
#print axioms StressSamples.factor
#print axioms StressSamples.factor_pos
#print axioms StressSamples.scaling
#print axioms StressSamples.one_mass
#print axioms StressSamples.mass_scale
#print axioms StressSamples.mass_limit
#print axioms StressSamples.unit_row

end StressSamples
