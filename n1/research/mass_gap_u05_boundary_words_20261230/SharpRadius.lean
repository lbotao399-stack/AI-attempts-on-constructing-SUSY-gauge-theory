import BoundaryWords.Orthogonal
import BoundaryWords.Perpendicular
import BoundaryWords.FrameCharge

/-! Congruence in the positive reference mass frame makes the massless skew form a contraction. No inverse of a massless form occurs. -/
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

omit [NeZero n] in
theorem right_contract {A B S Z : Op n} (q : star A*A + star B*B = star S*S)
    (t : S*Z = 1) : ‖A*Z‖ ≤ 1 := by
  have e : star (A*Z) * (A*Z) + star (B*Z) * (B*Z) = 1 := by
    have r := congrArg (fun X => star Z * X * Z) q
    simp only [mul_add,add_mul,mul_assoc] at r
    rw [star_mul,star_mul,mul_assoc,mul_assoc,r,t,mul_one,← star_mul,t,star_one]
  exact contract_of_pair e

def conjugated (U : Config n) (m : ℝ) (S : Op n) : Op n :=
  (frame U m)ᵀ * (charge*S) * frame U m

theorem sharp_frame (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    conjugated U m (overlap U) = charge * (overlap U * (frame U m * frame U m)) := by
  rw [conjugated,← mul_assoc,frame_symmetric h p b,mul_assoc charge,
    (frame_overlap h p b).eq.symm,mul_assoc,mul_assoc]

theorem sharp_radius (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    ‖conjugated U m (overlap U)‖ ≤ 1 := by
  rw [sharp_frame h p b]
  apply (norm_mul_le _ _).trans
  rw [charge_norm,one_mul]
  exact right_contract (mass_squares h m) (frame_right h p b)

#print axioms BoundaryWords.right_contract
#print axioms BoundaryWords.conjugated
#print axioms BoundaryWords.sharp_frame
#print axioms BoundaryWords.sharp_radius

end BoundaryWords
end
