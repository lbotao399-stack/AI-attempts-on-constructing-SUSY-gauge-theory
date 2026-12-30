import SoftRank.Readout

/-! Both tests have physical counting norm at most one and vary continuously on all links. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

omit [NeZero n] in
def calibrate (a : ℝ) (w : Slot n → ℂ) := (((a^2 * Real.sqrt a:ℝ):ℂ)⁻¹) • w

omit [NeZero n] in
theorem calibrated (ha : 0 < a) (w : Slot n → ℂ) :
    smearedGluinoRow a (calibrate a w) = w := by
  change ((a^2 * Real.sqrt a:ℝ):ℂ) • (((a^2 * Real.sqrt a:ℝ):ℂ)⁻¹ • w) = _
  exact smul_inv_smul₀ (by exact_mod_cast (by positivity : (a^2 * Real.sqrt a:ℝ) ≠ 0)) w

theorem sensor_continuous (a u m : ℝ) {z : Config n → Slot n → ℂ} (hz : Continuous z) :
    Continuous (fun U => sensor a u m U (z U)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.smul hz.star
  · exact continuous_const.smul (hz.matrix_vecMul (majoranaExtension_continuous m))

theorem sensor_bound (ha : 0 < a) (hu : 0 < u) (h : permitted (majoranaExtension U m) u ξ)
    (i : Fin 2) : len (sensor a u m U ξ i) ≤ Real.sqrt a := by
  have h1 : len (star ξ) = len ξ := by
    apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
    simp only [len_sq,Pi.star_apply,norm_star]
  fin_cases i
  · change len ((Real.sqrt a : ℂ) • star ξ) ≤ _
    rw [len_smul,h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) h.1
  · change len (((Real.sqrt a / u : ℝ):ℂ) • (ξ ᵥ* majoranaExtension U m)) ≤ _
    rw [len_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ Real.sqrt a/u)).trans
      (le_of_eq (div_mul_cancel₀ _ hu.ne'))

omit [NeZero n] in
theorem paid (ha : 0 < a) (h : len ξ ≤ Real.sqrt a) :
    physicalLen a (calibrate a ξ) ≤ 1 := by
  rw [← spacing ha,calibrated ha,Real.sqrt_inv,inv_mul_le_iff₀ (Real.sqrt_pos.mpr ha),mul_one]
  exact h

#print axioms SoftRank.calibrate
#print axioms SoftRank.calibrated
#print axioms SoftRank.sensor_continuous
#print axioms SoftRank.sensor_bound
#print axioms SoftRank.paid

end SoftRank
end
