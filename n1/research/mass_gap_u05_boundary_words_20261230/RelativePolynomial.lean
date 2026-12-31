import BoundaryWords.RelativeMonomial

/-! Pass from the rows to the unmodified ordered polynomial with all lower degree terms. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

def envelope (U : Config n) (m : ℝ) (w : Obs n) := ‖vacuum U m‖ * weighted m w

theorem envelope_nn (U : Config n) (m : ℝ) (w : Obs n) : 0 ≤ envelope U m w :=
  mul_nonneg (norm_nonneg _) (weighted_pos _ _)

theorem sharp_env (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (w : Obs n) :
    ‖berezinOf (charge*overlap U) w‖ ≤ envelope U m w := by
  rw [coeff_read,envelope,weighted,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,mul_left_comm ‖vacuum U m‖]
  exact mul_le_mul_of_nonneg_left (measured_sharp he h p b l.toList) (norm_nonneg _)

theorem gap_env (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ u) (z : narrow n m u) (w : Obs n) :
    ‖berezinOf (charge*smooth U u) w - berezinOf (charge*overlap U) w‖ ≤
      envelope U m w * (2 * pairError n m u) := by
  rw [coeff_read (smooth U u),coeff_read (overlap U),← Finset.sum_sub_distrib,
    envelope,weighted,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub,norm_mul,mul_left_comm ‖vacuum U m‖,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (measured_gap he h p b a z l.toList) (norm_nonneg _)

#print axioms BoundaryWords.envelope
#print axioms BoundaryWords.envelope_nn
#print axioms BoundaryWords.sharp_env
#print axioms BoundaryWords.gap_env

end BoundaryWords
end
