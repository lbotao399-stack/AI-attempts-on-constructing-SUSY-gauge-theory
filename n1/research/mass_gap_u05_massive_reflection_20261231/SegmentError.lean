import MassBridge.Direction

/-! Perturbations at any point in the physical mass interval, paid by its right endpoint. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open XuGap.OriginalMeasure XuGap.ActualU1SignScalarU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open SeaDisk
variable {A : Op n}

theorem segment_perturb_rows (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (f : t ≤ m) (q : ‖A-massive U t‖ ≤ r) (w : Fin k → Slot n) :
    ‖source A w - source (massive U t) w‖ ≤
      ‖vacuum U m‖ * (((Real.sqrt m)⁻¹)^k * loss (drift n m r)) := by
  haveI := slot_nonzero n
  have j := (norm_nonneg _).trans q
  have g := (transformed_gap h p b A (massive U t)).trans (div_le_div_of_nonneg_right q p.le)
  have v := segment_bound h p b a f
  have e : ‖transformed U m A‖ ≤ 1 + r/m := by
    linarith only [norm_sub_norm_le (transformed U m A) (transformed U m (massive U t)),g,v]
  rw [relative_source he h p b,relative_source he h p b (massive U t),← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ((rows_excess (by positivity) (skewPart_skew _) e
    (skewPart_skew _) v g (orderedMatrix (frame U m)) (slotOrder n ∘ w)).trans ?_)
    (norm_nonneg _)
  rw [mul_left_comm (Real.exp _)]
  have z := double_count n
  exact mul_le_mul (frame_rows h p b k) (loss_bound (by positivity)
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : (slotCount n-k)/2 ≤ pairCount n)) (by positivity)))
      (by positivity) (by positivity)


theorem segment_perturbation (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (f : t ≤ m) (q : ‖A-massive U t‖ ≤ r) (w : Obs n) :
    ‖berezinOf (charge*A) w - berezinOf (charge*massive U t) w‖ ≤
      envelope U m w * loss (drift n m r) := by
  rw [coeff_read A,coeff_read (massive U t),← Finset.sum_sub_distrib,
    envelope,weighted,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub,norm_mul,mul_left_comm ‖vacuum U m‖,mul_assoc,mul_assoc,
    berezinOf_mon,berezinOf_mon]
  exact mul_le_mul_of_nonneg_left (segment_perturb_rows he h p b a f q l.toList.get) (norm_nonneg _)

#print axioms MassBridge.segment_perturb_rows
#print axioms MassBridge.segment_perturbation

end MassBridge
end
