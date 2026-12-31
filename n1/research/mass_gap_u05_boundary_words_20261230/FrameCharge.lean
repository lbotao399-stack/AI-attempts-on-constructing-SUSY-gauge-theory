import BoundaryWords.ReferenceBall

/-! The frame is symmetric for the charge pairing and fixes the orientation including the Pfaffian phase. -/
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

theorem complement_symmetric (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    (complement U m)ᵀ * charge = charge * complement U m := by
  rw [complement,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one,
    actual_massive_charge_bilinear β U h m]

theorem frame_symmetric (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    (frame U m)ᵀ * charge = charge * frame U m :=
  binMatrix_bilinear _ _ (inside h p b) (complement_symmetric h m)

theorem frame_overlap (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    Commute (overlap U) (frame U m) := by
  apply binMatrix_commute_of _ _ (inside h p b)
  unfold Commute SemiconjBy complement massive
  simp only [mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,
    mul_smul_comm,smul_mul_assoc]

theorem charged (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    (frame U m)ᵀ * majoranaMatrix U m * frame U m = charge := by
  have e := binMatrix_congr_to_C _ _ (inside h p b) (complement_symmetric h m)
  rwa [complement,sub_sub_cancel] at e

theorem frame_orientation (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) :
    (orderedMatrix (frame U m)).det * vacuum U m = 1 := by
  have q := pf_congr_even (slotCount_even n) (orderedMatrix (majoranaMatrix U m))
    (orderedMatrix (frame U m))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,charged h p b,charge_orientation he] at q
  exact q.symm

#print axioms BoundaryWords.complement_symmetric
#print axioms BoundaryWords.frame_symmetric
#print axioms BoundaryWords.frame_overlap
#print axioms BoundaryWords.charged
#print axioms BoundaryWords.frame_orientation

end BoundaryWords
end
