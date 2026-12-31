import BoundaryWords.SegmentIntegral

/-! Every denominator on the closed mass interval is bounded below by the sharp denominator. -/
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

theorem segment_floor (he : Even n) (a : 0 ≤ t) (b : t ≤ 1) (β : ℝ) :
    ‖denominator (n:=n) β 0‖ ≤ ‖denominator (n:=n) β t‖ := by
  rcases a.eq_or_lt with e|e
  · rw [e]
  · exact vacuum_comparison he e b β

theorem segment_expect (he : Even n) (q : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) (β : ℝ) (h : denominator (n:=n) β 0 ≠ 0)
    (w : ∀ U, weighted m (P U) ≤ B) :
    ‖expect β t P‖ ≤ (‖denominator (n:=n) β m‖ / ‖denominator (n:=n) β 0‖) * B := by
  change ‖linkRead β (sharpValue P t) / denominator (n:=n) β t‖ ≤ _
  rw [norm_div,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr h)
    (segment_floor he a (e.trans b) β)).trans (div_le_div_of_nonneg_right
    ((segment_integral he q p b a e β).trans (seaCost_sup he q p b w β)) (norm_nonneg _))

#print axioms BoundaryWords.segment_floor
#print axioms BoundaryWords.segment_expect

end BoundaryWords
end
