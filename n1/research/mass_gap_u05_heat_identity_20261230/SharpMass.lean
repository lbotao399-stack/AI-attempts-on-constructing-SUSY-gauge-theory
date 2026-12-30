import ThermalWords.Sharp
import ThermalWords.MassEquation

/-! Uniform control in the mass with no inverse of the overlap. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}

theorem overlap_bound (p : gaugeDensity β U ≠ 0) : ‖overlap U‖ ≤ 1 := by
  have hP : ‖polarity (wilsonH U)‖ ≤ 1 := by
    rw [actual_polarity_is_spectral_sign β U p]
    exact spec_bound _ zero_le_one (fun i => by split <;> norm_num)
  rw [overlap,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have ha := (norm_mul_le (chir (n:=n)) (polarity (wilsonH U)))
  rw [chir_norm,one_mul] at ha
  have ht := norm_add_le (1:Op n) (chir * polarity (wilsonH U))
  rw [norm_one] at ht
  linarith

omit [NeZero n] in
theorem withMass_error {R S : Op n} (m : ℝ) :
    ‖withMass R m - withMass S m‖ = |1-m| * ‖R-S‖ := by
  rw [withMass,withMass,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_eq_abs]

theorem withMass_bound {S : Op n} (p : ‖S‖ ≤ 1) (hm : |m| ≤ 1) :
    ‖withMass S m‖ ≤ 3 := by
  unfold withMass
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,norm_one]
  have q := abs_sub (1:ℝ) m
  linarith [abs_one (α:=ℝ),mul_le_mul_of_nonneg_left p (abs_nonneg (1-m))]

theorem massive_error (p : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) (m : ℝ) :
    ‖withMass (smooth U u) m - massive U m‖ ≤ |1-m| * Real.exp (-u) := by
  change ‖withMass _ _ - withMass (overlap U) m‖ ≤ _
  rw [withMass_error]
  exact mul_le_mul_of_nonneg_left (smooth_error p hu) (abs_nonneg _)

#print axioms ThermalWords.overlap_bound
#print axioms ThermalWords.withMass_error
#print axioms ThermalWords.withMass_bound
#print axioms ThermalWords.massive_error

end ThermalWords
end
