import BoundaryWords.RelativeIdentity
import ThermalWords.MassTrace

/-! Relative sharp and heat error bounds, with the vacuum at a positive auxiliary mass covering all source degrees. -/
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

theorem frame_rows (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) (k : ℕ) :
    ‖orderedMatrix (frame U m)‖^k ≤ ((Real.sqrt m)⁻¹)^k :=
  pow_le_pow_left₀ (norm_nonneg _) ((reorder_bound (frame U m) (slotOrder n).symm).trans
    (root_bound h p b)) _

theorem relative_bound (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (w : Fin k → Slot n) :
    ‖source (overlap U) w‖ ≤ ‖vacuum U m‖ * ((Real.sqrt m)⁻¹)^k := by
  haveI := slot_nonzero n
  rw [relative_source he h p b,norm_mul]
  exact mul_le_mul_of_nonneg_left ((rows_bound (skewPart_skew _) (sharp_bound h p b)
    (orderedMatrix (frame U m)) _).trans (frame_rows h p b k)) (norm_nonneg _)

theorem relative_gap (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ u) (w : Fin k → Slot n) :
    ‖source (smooth U u) w - source (overlap U) w‖ ≤
      ‖vacuum U m‖ * (Real.exp ((((slotCount n-k)/2:ℕ):ℝ)*(Real.exp (-u)/m)) *
        (((Real.sqrt m)⁻¹)^k * ((((slotCount n-k)/2:ℕ):ℝ) * (Real.exp (-u)/m)))) := by
  haveI := slot_nonzero n
  have d := transformed_heat h p b a
  have r := sharp_bound h p b
  have e : ‖transformed U m (smooth U u)‖ ≤ 1 + Real.exp (-u)/m := by
    linarith only [norm_sub_norm_le (transformed U m (smooth U u))
      (transformed U m (overlap U)), d, r]
  rw [relative_source he h p b,relative_source he h p b (overlap U),← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ((rows_excess (by positivity) (skewPart_skew _) e
    (skewPart_skew _) r d (orderedMatrix (frame U m)) (slotOrder n ∘ w)).trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (frame_rows h p b k)
    (by positivity)) (by positivity)

#print axioms BoundaryWords.frame_rows
#print axioms BoundaryWords.relative_bound
#print axioms BoundaryWords.relative_gap

end BoundaryWords
end
