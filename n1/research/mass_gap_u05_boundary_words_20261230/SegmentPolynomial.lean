import BoundaryWords.SegmentRows
import BoundaryWords.RelativePolynomial

/-! Uniform relative bounds retain all source terms and all subtraction terms. -/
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

theorem segment_env (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (e : t ≤ m) (w : Obs n) :
    ‖berezinOf (charge*massive U t) w‖ ≤ envelope U m w := by
  rw [coeff_read,envelope,weighted,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,mul_left_comm ‖vacuum U m‖,berezinOf_mon]
  exact mul_le_mul_of_nonneg_left (segment_rows he h p b a e l.toList.get) (norm_nonneg _)

theorem segment_lip (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ t) (e : t ≤ m)
    (f : 0 ≤ s) (g : s ≤ m) (w : Obs n) :
    ‖berezinOf (charge*massive U t) w - berezinOf (charge*massive U s) w‖ ≤
      envelope U m w * stepCost n m t s := by
  rw [coeff_read (massive U t),coeff_read (massive U s),← Finset.sum_sub_distrib,
    envelope,weighted,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub,norm_mul,mul_left_comm ‖vacuum U m‖,mul_assoc,mul_assoc,
    berezinOf_mon,berezinOf_mon]
  exact mul_le_mul_of_nonneg_left (segment_rows_lip he h p b a e f g l.toList.get) (norm_nonneg _)

#print axioms BoundaryWords.segment_env
#print axioms BoundaryWords.segment_lip

end BoundaryWords
end
