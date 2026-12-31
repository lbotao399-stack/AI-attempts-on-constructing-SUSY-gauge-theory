import BoundaryWords.ReferenceBall

/-! Orthogonality of the two overlap summands as real operators. This uses the unitary Wilson sign only on admitted links. -/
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

theorem normal_partition (h : gaugeDensity β U ≠ 0) :
    star (overlap U) * (1-overlap U) + star (1-overlap U) * overlap U = 0 := by
  let V := chir * polarity (wilsonH U)
  have g : star V * V = 1 := overlap_unitary_factor β U h
  have q : 1 - overlap U = (1/2:ℂ) • (1-V) := by
    change 1 - (1/2:ℂ) • (1+V) = _
    module
  rw [q]
  change star ((1/2:ℂ) • (1+V)) * ((1/2:ℂ) • (1-V)) +
    star ((1/2:ℂ) • (1-V)) * ((1/2:ℂ) • (1+V)) = 0
  simp only [star_smul,star_add,star_sub,star_one,smul_mul_assoc,mul_smul_comm,
    add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one,g]
  module

theorem mass_split (U : Config n) (m : ℝ) :
    massive U m = overlap U + (m:ℂ) • (1-overlap U) := by
  unfold massive
  module

theorem mass_squares (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (overlap U)*overlap U +
      star ((m:ℂ) • (1-overlap U))*((m:ℂ) • (1-overlap U)) =
    star (massive U m) * massive U m := by
  have r : star (m:ℂ) = m := Complex.conj_ofReal _
  have e : star (overlap U) * ((m:ℂ) • (1-overlap U)) +
      star ((m:ℂ) • (1-overlap U))*overlap U = 0 := by
    rw [mul_smul_comm,star_smul,r,smul_mul_assoc,← smul_add,normal_partition h,smul_zero]
  rw [mass_split,star_add,add_mul,mul_add,mul_add]
  linear_combination (norm := abel) -e

#print axioms BoundaryWords.normal_partition
#print axioms BoundaryWords.mass_split
#print axioms BoundaryWords.mass_squares

end BoundaryWords
end
