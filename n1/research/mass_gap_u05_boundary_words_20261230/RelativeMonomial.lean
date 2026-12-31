import BoundaryWords.PairWindow
import ThermalWords.Nearby

/-! Sharp and heat estimates for each free monomial. Repeated labels, k above the dimension and zero sharp vacuum are included. -/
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

theorem measured_sharp (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (l : List (Slot n)) :
    ‖berezinOf (charge*overlap U) (mon l)‖ ≤
      ‖vacuum U m‖ * ((Real.sqrt m)⁻¹)^l.length := by
  rw [berezinOf_mon]
  exact relative_bound he h p b l.get

theorem measured_gap (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ u) (z : narrow n m u) (l : List (Slot n)) :
    ‖berezinOf (charge*smooth U u) (mon l) - berezinOf (charge*overlap U) (mon l)‖ ≤
      ‖vacuum U m‖ * (((Real.sqrt m)⁻¹)^l.length * (2 * pairError n m u)) := by
  rw [berezinOf_mon,berezinOf_mon]
  apply (relative_gap he h p b a l.get).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (narrow_exp z p _) (pairError_le _ p _ _)
    (by positivity) (by norm_num)) (by positivity)

def weighted (m : ℝ) (w : Obs n) :=
  ∑ l ∈ (coeffs w).support, ‖coeffs w l‖ * ((Real.sqrt m)⁻¹)^l.toList.length

omit [NeZero n] in
theorem weighted_pos (m : ℝ) (w : Obs n) : 0 ≤ weighted m w :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem weighted_cont (m : ℝ) (g : P ∈ Good n) : Continuous fun U => weighted m (P U) :=
  cost_continuous g (fun l => ((Real.sqrt m)⁻¹)^l.toList.length)

#print axioms BoundaryWords.measured_sharp
#print axioms BoundaryWords.measured_gap
#print axioms BoundaryWords.weighted
#print axioms BoundaryWords.weighted_pos
#print axioms BoundaryWords.weighted_cont

end BoundaryWords
end
