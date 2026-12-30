import ThermalWords.RealMass

/-! The soft vacuum never crosses zero for masses from zero to one. Apply the original binomial congruence inside its open ball. -/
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
open XuGap.ActualU2VacuumSign XuGap.ActualU2JDet
open XuGap.ActualU2PfaffianBinomial XuGap.OriginalMeasure

theorem soft_mass_bilinear (U : Config n) (u m : ℝ) :
    (withMass (smooth U u) m)ᵀ * charge = charge * withMass (smooth U u) m := by
  have t : (smooth U u)ᵀ * charge = charge * smooth U u :=
    soft_bilinear _ (wilson_H_J_bilinear U) u
  rw [withMass,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_one,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,one_mul,mul_one,t]

theorem local_nonzero (he : Even n) (U : Config n) (u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    localVacuum U u m ≠ 0 := by
  let Z := ((1-m:ℝ):ℂ) • (1 - smooth U u)
  have hz : ‖Z‖ < 1 := by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
    have g : ‖1 - smooth U u‖ < 1 := complement_strict _ _
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-m ≤ 1)).trans_lt g
  have t : withMass (smooth U u) m = 1-Z := by
    unfold withMass Z
    push_cast
    module
  have e : Zᵀ * charge = charge * Z := by
    have h := soft_mass_bilinear U u m
    rw [t,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one] at h
    exact sub_right_inj.mp h
  have ha := pf_congr_even (slotCount_even n)
    (orderedMatrix (charge * withMass (smooth U u) m)) (orderedMatrix (binMatrix Z))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul] at ha
  have b : (binMatrix Z)ᵀ * (charge * withMass (smooth U u) m) * binMatrix Z = charge :=
    by rw [t,binMatrix_congr_to_C charge Z hz e]
  rw [b,charge_orientation he] at ha
  intro h
  unfold localVacuum at h
  rw [h,mul_zero] at ha
  exact one_ne_zero ha

#print axioms ThermalWords.soft_mass_bilinear
#print axioms ThermalWords.local_nonzero

end ThermalWords
end
