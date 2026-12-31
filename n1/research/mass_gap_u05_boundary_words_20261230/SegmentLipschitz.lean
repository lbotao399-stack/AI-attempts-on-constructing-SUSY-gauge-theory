import BoundaryWords.RatioEstimate

/-! Normalized variation on the closed interval, including the massless endpoint. -/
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

theorem segment_expect_lip (he : Even n) (q : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) (f : 0 ≤ s) (g : s ≤ m)
    (β : ℝ) (h : denominator (n:=n) β 0 ≠ 0) (w : ∀ U, weighted m (P U) ≤ B) :
    ‖expect β t P - expect β s P‖ ≤
      ((‖denominator (n:=n) β m‖ / ‖denominator (n:=n) β 0‖) * B *
        (1 + ‖denominator (n:=n) β m‖ / ‖denominator (n:=n) β 0‖)) * stepCost n m t s := by
  have h0 := norm_pos_iff.mpr h
  have j := norm_pos_iff.mp (h0.trans_le (segment_floor he f (g.trans b) β))
  exact ratio_estimate h0 (segment_floor he a (e.trans b) β) j
    ((segment_integral_lip he q p b a e f g β).trans (mul_le_mul_of_nonneg_right
      (seaCost_sup he q p b w β) (stepCost_nonneg _ p t s)))
    (segment_denominator he p b a e f g β) (segment_expect he q p b f g β h w)

#print axioms BoundaryWords.segment_expect_lip

end BoundaryWords
end
