import ThermalWords.Response

/-! On the support of the gauge measure the operator norm error is at most exp(-u) at zero mass. -/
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

def smooth (U : Config n) (u : ℝ) := soft (filling (actual_wilson_hermitian U) u)

theorem admitted_gap (p : gaugeDensity β U ≠ 0) (i : Slot n) :
    1/4 ≤ ((actual_wilson_hermitian U).eigenvalues i)^2 :=
  hermitian_gap_from_slack _ _ (actual_slack_admitted β U p) i

theorem switch_error (p : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) :
    ‖switch (actual_wilson_hermitian U) u - polarity (wilsonH U)‖ ≤ 2 * Real.exp (-u) := by
  rw [switch_spec,actual_polarity_is_spectral_sign β U p,← spec_sub]
  exact spec_bound _ (by positivity) (fun i => response_tail hu (admitted_gap p i))

theorem smooth_error (p : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) :
    ‖smooth U u - overlap U‖ ≤ Real.exp (-u) := by
  let S := switch (actual_wilson_hermitian U) u
  let P := polarity (wilsonH U)
  change ‖(1/2:ℂ) • (1 + chir * S) - (1/2:ℂ) • (1 + chir * P)‖ ≤ _
  rw [← smul_sub,add_sub_add_left_eq_sub,← mul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [chir_norm,one_mul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [show ‖S-P‖ ≤ 2 * Real.exp (-u) from switch_error p hu]

theorem smooth_bound (U : Config n) (u : ℝ) : ‖smooth U u‖ ≤ 1 := by
  let S := switch (actual_wilson_hermitian U) u
  change ‖(1/2:ℂ) • (1 + chir*S)‖ ≤ _
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have q : ‖chir * S‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by rw [chir_norm,one_mul]; exact switch_bound _ _)
  have t := norm_add_le (1 : Op n) (chir*S)
  rw [norm_one] at t
  linarith

#print axioms ThermalWords.smooth
#print axioms ThermalWords.admitted_gap
#print axioms ThermalWords.switch_error
#print axioms ThermalWords.smooth_error
#print axioms ThermalWords.smooth_bound

end ThermalWords
end
