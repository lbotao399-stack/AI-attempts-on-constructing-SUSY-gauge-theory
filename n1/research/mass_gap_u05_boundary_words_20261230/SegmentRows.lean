import BoundaryWords.MassSegment
import BoundaryWords.PairWindow

/-! A single auxiliary mass controls every row minor and its variation on the full interval. -/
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
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
variable {s₁ s₂ : ℝ}

def stepCost (n : ℕ) (m t s : ℝ) : ℝ := (pairCount n:ℝ) * (|t-s|/m)

theorem stepCost_nonneg (n : ℕ) (p : 0 < m) (t s : ℝ) : 0 ≤ stepCost n m t s := by
  unfold stepCost
  positivity

theorem segment_rows (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (e : t ≤ m) (w : Fin k → Slot n) :
    ‖source (massive U t) w‖ ≤ ‖vacuum U m‖ * ((Real.sqrt m)⁻¹)^k := by
  haveI := slot_nonzero n
  rw [relative_source he h p b,norm_mul]
  exact mul_le_mul_of_nonneg_left ((rows_bound (skewPart_skew _) (segment_bound h p b a e)
    (orderedMatrix (frame U m)) _).trans (frame_rows h p b k)) (norm_nonneg _)

theorem segment_rows_lip (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (e : t ≤ m)
    (f : 0 ≤ s) (g : s ≤ m) (w : Fin k → Slot n) :
    ‖source (massive U t) w - source (massive U s) w‖ ≤
      ‖vacuum U m‖ * (((Real.sqrt m)⁻¹)^k * stepCost n m t s) := by
  haveI := slot_nonzero n
  rw [relative_source he h p b,relative_source he h p b (massive U s),← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ((rows_lip (skewPart_skew _) (segment_bound h p b a e)
    (skewPart_skew _) (segment_bound h p b f g) (orderedMatrix (frame U m))
    (slotOrder n ∘ w)).trans ?_) (norm_nonneg _)
  have z := double_count n
  exact mul_le_mul (frame_rows h p b k) (mul_le_mul
    (by exact_mod_cast (by omega : (slotCount n-k)/2 ≤ pairCount n))
    (mass_step h p b t s) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)

#print axioms BoundaryWords.stepCost
#print axioms BoundaryWords.stepCost_nonneg
#print axioms BoundaryWords.segment_rows
#print axioms BoundaryWords.segment_rows_lip

end BoundaryWords
end
