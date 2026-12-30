import ThermalWords.StrictTail
import ThermalWords.ChargeTranspose
import XuGap.ActualU2VacuumSign

/-! Charge and real structure for the finite Wilson response. The transpose and adjoint implement different operations. -/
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

theorem smooth_star (U : Config n) (u : ℝ) :
    star (smooth U u) = chir * smooth U u * chir := by
  let S := switch (actual_wilson_hermitian U) u
  have t : star S = S := switch_star _ _
  change star ((1/2:ℂ) • (1 + chir*S)) = chir * ((1/2:ℂ) • (1 + chir*S)) * chir
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,t,mul_smul_comm,smul_mul_assoc,
    mul_add,mul_one,← mul_assoc chir chir,actual_chir_sq,one_mul,
    add_mul,actual_chir_sq]
  norm_num

theorem smooth_J (U : Config n) (u : ℝ) :
    (smooth U u).map star * J = J * smooth U u := by
  let D := smooth U u
  have hd : Dᵀ * charge = charge * D :=
    soft_bilinear _ (wilson_H_J_bilinear U) u
  rw [charge_eq] at hd
  simp only [neg_mul,mul_neg,neg_inj] at hd
  rw [map_star_transpose,smooth_star,Matrix.transpose_mul,Matrix.transpose_mul,chir_transpose]
  change chir * (Dᵀ * chir) * J = J * D
  calc
    _ = chir * (Dᵀ * (chir * J)) := by simp [mul_assoc]
    _ = chir * (Dᵀ * (J * chir)) := by rw [chir_J_commute]
    _ = chir * ((J * chir) * D) := by rw [hd]
    _ = J*D := by
      rw [← mul_assoc chir (J*chir) D,← mul_assoc chir J chir,chir_J_commute,
        mul_assoc J chir chir,actual_chir_sq,mul_one]

theorem withMass_J (U : Config n) (u m : ℝ) :
    (withMass (smooth U u) m).map star * J = J * withMass (smooth U u) m := by
  have e : (withMass (smooth U u) m).map star =
      withMass ((smooth U u).map star) m := by
    ext i j
    by_cases t : i = j <;> simp [withMass,Matrix.one_apply,t]
  rw [e,withMass,withMass,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,one_mul,mul_one,smooth_J]

#print axioms ThermalWords.smooth_star
#print axioms ThermalWords.smooth_J
#print axioms ThermalWords.withMass_J

end ThermalWords
end
