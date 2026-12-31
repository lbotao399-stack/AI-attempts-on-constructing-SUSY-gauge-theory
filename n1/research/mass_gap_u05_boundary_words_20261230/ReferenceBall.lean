import ThermalWords.ChargedContraction

/-! The sharp massive reference form has a convergent binomial frame on the support of the admitted gauge law. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}

def complement (U : Config n) (m : ℝ) : Op n := 1 - massive U m

def frame (U : Config n) (m : ℝ) := binMatrix (complement U m)

theorem in_ball (h : gaugeDensity β U ≠ 0) (b : m ≤ 1) : ‖complement U m‖ ≤ 1-m := by
  have e : complement U m = ((1-m:ℝ):ℂ) • (1 - overlap U) := by
    unfold complement massive
    module
  rw [e,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (by linarith) (overlap_complement_norm β U h)

theorem inside (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    ‖complement U m‖ < 1 := (in_ball h b).trans_lt (by linarith)

theorem frame_square (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    frame U m * frame U m * massive U m = 1 := by
  have q := binMatrix_square_mul _ (inside h p b)
  rwa [complement,sub_sub_cancel] at q

theorem frame_right (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    massive U m * (frame U m * frame U m) = 1 :=
  Matrix.mul_eq_one_comm.mp (frame_square h p b)

#print axioms BoundaryWords.complement
#print axioms BoundaryWords.frame
#print axioms BoundaryWords.in_ball
#print axioms BoundaryWords.inside
#print axioms BoundaryWords.frame_square
#print axioms BoundaryWords.frame_right

end BoundaryWords
end
