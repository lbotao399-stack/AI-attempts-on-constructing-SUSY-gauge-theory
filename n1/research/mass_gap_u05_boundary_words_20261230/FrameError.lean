import BoundaryWords.SharpRadius
import BoundaryWords.RootBound
import ThermalWords.Sharp

/-! A small operator error after changing the reference frame, independent of the dimension and of the vacuum at zero mass. -/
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

def transformed (U : Config n) (m : ℝ) (S : Op n) :=
  skewPart (orderedMatrix (conjugated U m S))

theorem sharp_bound (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    ‖transformed U m (overlap U)‖ ≤ 1 :=
  (skew_bound (orderedMatrix (conjugated U m (overlap U)))).trans
    ((reorder_bound (conjugated U m (overlap U)) (slotOrder n).symm).trans (sharp_radius h p b))

theorem conjugate_bound (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1)
    (S : Op n) : ‖conjugated U m S‖ ≤ ‖S‖ / m := by
  let T := frame U m
  have q : ‖charge*S‖ ≤ ‖S‖ := by simpa only [charge_norm,one_mul] using norm_mul_le charge S
  calc
    _ ≤ (‖T‖ * ‖S‖) * ‖T‖ := (norm_mul_le (Tᵀ * (charge*S)) T).trans
      (mul_le_mul_of_nonneg_right ((norm_mul_le Tᵀ (charge*S)).trans
        (mul_le_mul (transpose_bound T) q (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
    _ = ‖S‖ * (‖T‖*‖T‖) := by ring
    _ ≤ ‖S‖ / m := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (root2_bound h p b) (norm_nonneg _)

theorem transformed_gap (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1)
    (S Q : Op n) :
    ‖transformed U m S - transformed U m Q‖ ≤ ‖S-Q‖ / m := by
  apply (skew_gap (orderedMatrix (conjugated U m S))
    (orderedMatrix (conjugated U m Q))).trans
  have e : orderedMatrix (conjugated U m S) - orderedMatrix (conjugated U m Q) =
      orderedMatrix (conjugated U m (S-Q)) := by
    rw [conjugated,conjugated,conjugated,mul_sub,mul_sub,sub_mul]
    rfl
  rw [e]
  exact (reorder_bound (conjugated U m (S-Q)) (slotOrder n).symm).trans (conjugate_bound h p b (S-Q))

theorem transformed_heat (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ u) :
    ‖transformed U m (smooth U u) - transformed U m (overlap U)‖ ≤ Real.exp (-u) / m :=
  (transformed_gap h p b _ _).trans (div_le_div_of_nonneg_right (smooth_error h a) p.le)

#print axioms BoundaryWords.transformed
#print axioms BoundaryWords.sharp_bound
#print axioms BoundaryWords.conjugate_bound
#print axioms BoundaryWords.transformed_gap
#print axioms BoundaryWords.transformed_heat

end BoundaryWords
end
