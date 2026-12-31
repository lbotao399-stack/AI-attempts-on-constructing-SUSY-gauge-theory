import SeaDisk.MassLine
import BoundaryWords.SegmentPolynomial

/-! Complex operator perturbations are allowed without reality, gauge covariance or preserved chirality. The reference measure is unchanged. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}

def loss (x : ℝ) := Real.exp x * x

def drift (n : ℕ) (m r : ℝ) := (pairCount n:ℝ)*(r/m)

theorem loss_bound (h : 0 ≤ r) (e : r ≤ t) : loss r ≤ loss t :=
  mul_le_mul (Real.exp_le_exp.mpr e) e h (Real.exp_pos _).le

theorem drift_nn (n : ℕ) (p : 0 < m) (v : 0 ≤ r) : 0 ≤ drift n m r :=
  mul_nonneg (by positivity) (div_nonneg v p.le)

theorem perturb_rows (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (q : ‖A-overlap U‖ ≤ r) (w : Fin k → Slot n) :
    ‖source A w - source (overlap U) w‖ ≤
      ‖vacuum U m‖ * (((Real.sqrt m)⁻¹)^k * loss (drift n m r)) := by
  haveI := slot_nonzero n
  have j := (norm_nonneg _).trans q
  have g := (transformed_gap h p b A (overlap U)).trans (div_le_div_of_nonneg_right q p.le)
  have v := sharp_bound h p b
  have e : ‖transformed U m A‖ ≤ 1 + r/m := by
    linarith only [norm_sub_norm_le (transformed U m A) (transformed U m (overlap U)),g,v]
  rw [relative_source he h p b,relative_source he h p b (overlap U),← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ((rows_excess (by positivity) (skewPart_skew _) e
    (skewPart_skew _) v g (orderedMatrix (frame U m)) (slotOrder n ∘ w)).trans ?_)
    (norm_nonneg _)
  rw [mul_left_comm (Real.exp _)]
  have z := double_count n
  exact mul_le_mul (frame_rows h p b k) (loss_bound (by positivity)
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : (slotCount n-k)/2 ≤ pairCount n)) (by positivity)))
      (by positivity) (by positivity)

#print axioms SeaDisk.loss
#print axioms SeaDisk.drift
#print axioms SeaDisk.loss_bound
#print axioms SeaDisk.drift_nn
#print axioms SeaDisk.perturb_rows

end SeaDisk
end
