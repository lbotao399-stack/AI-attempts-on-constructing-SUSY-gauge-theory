import ThermalWords.SoftReality

/-! Reality of the soft Pfaffian in the physical orientation at arbitrary real mass. -/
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

def localVacuum (U : Config n) (u m : ℝ) :=
  pfaffianOrdered (slotCount n) (orderedMatrix (charge * withMass (smooth U u) m))

theorem real_congruence {D : Op n} (hd : D.map star * J = J*D) :
    (charge*D).map star = Jᵀ*(charge*D)*J := by
  have hb : D.map star = -(J*D*J) := by
    have t := congrArg (fun X : Op n => X * J) hd
    change D.map star * J * J = J * D * J at t
    rw [mul_assoc,J_square,mul_neg,mul_one] at t
    exact neg_eq_iff_eq_neg.mp t
  change (charge*D).map (starRingEnd ℂ) = _
  rw [Matrix.map_mul]
  change charge.map star * D.map star = _
  rw [charge_real,hb,J_transpose]
  have hc : charge (n:=n) * J = J * charge := by
    rw [charge_eq]
    simp only [neg_mul,mul_neg]
    rw [mul_assoc,chir_J_commute,←mul_assoc]
  simp only [mul_neg,neg_mul,mul_assoc]
  rw [← mul_assoc charge J,hc,mul_assoc]

theorem local_real (U : Config n) (u m : ℝ) :
    star (localVacuum U u m) = localVacuum U u m := by
  unfold localVacuum
  apply pf_real_even (slotCount_even n) _ (orderedMatrix J) ordered_J_det
  rw [← ordered_conj,real_congruence (withMass_J U u m),ordered_mul,ordered_mul,ordered_transpose]

theorem local_im (U : Config n) (u m : ℝ) : (localVacuum U u m).im = 0 := by
  have a := congrArg Complex.im (local_real U u m)
  change ((starRingEnd ℂ) (localVacuum U u m)).im = _ at a
  rw [Complex.conj_im] at a
  linarith

#print axioms ThermalWords.localVacuum
#print axioms ThermalWords.real_congruence
#print axioms ThermalWords.local_real
#print axioms ThermalWords.local_im

end ThermalWords
end
