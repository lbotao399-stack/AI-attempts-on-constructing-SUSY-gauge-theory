import ThermalWords.SharpMass

/-! The sharper unit ball estimate uses the two convex coefficients of the massive sign form. -/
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

theorem signs_contraction {S : Op n} (h : ‖S‖ ≤ 1) (hm : |m| ≤ 1) :
    ‖withMass ((1/2:ℂ) • (1 + chir*S)) m‖ ≤ 1 := by
  have e : withMass ((1/2:ℂ) • (1 + chir*S)) m =
      (((1+m)/2:ℝ):ℂ) • (1:Op n) + (((1-m)/2:ℝ):ℂ) • (chir*S) := by
    unfold withMass
    push_cast
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hh := (norm_mul_le (chir (n:=n)) S)
  rw [chir_norm,one_mul] at hh
  rw [abs_le] at hm
  rw [norm_smul,norm_one,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (1+m)/2),
    abs_of_nonneg (by linarith : 0 ≤ (1-m)/2)]
  nlinarith

theorem massive_contraction (p : gaugeDensity β U ≠ 0) (hm : |m| ≤ 1) :
    ‖massive U m‖ ≤ 1 := by
  have g : ‖polarity (wilsonH U)‖ ≤ 1 := by
    rw [actual_polarity_is_spectral_sign β U p]
    exact spec_bound _ zero_le_one (fun i => by split <;> norm_num)
  exact signs_contraction g hm

theorem smooth_contraction (U : Config n) (u : ℝ) (hm : |m| ≤ 1) :
    ‖withMass (smooth U u) m‖ ≤ 1 :=
  signs_contraction (switch_bound (actual_wilson_hermitian U) u) hm

#print axioms ThermalWords.signs_contraction
#print axioms ThermalWords.massive_contraction
#print axioms ThermalWords.smooth_contraction

end ThermalWords
end
