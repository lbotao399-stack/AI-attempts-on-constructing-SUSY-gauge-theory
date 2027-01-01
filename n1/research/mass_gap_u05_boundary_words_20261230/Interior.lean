import BoundaryWords.Bands
import BoundaryWords.Gauge

/-! Every interior mode is continuous, gauge invariant and supported on links internal to the upper half. -/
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
open scoped Classical

theorem deep_cont (a : Fin 4) (k : ℕ) : Continuous (deepPart (n:=n) a k) := by
  apply continuous_finset_sum
  intro x _
  by_cases h : inner a k x
  · simp only [if_pos h]
    exact mode_cont _ _
  · simp only [if_neg h]
    exact continuous_const

theorem edge_cont (a : Fin 4) (k : ℕ) : Continuous (edgePart (n:=n) a k) := by
  apply continuous_finset_sum
  intro x _
  by_cases h : interfaceSite a k x
  · simp only [if_pos h]
    exact mode_cont _ _
  · simp only [if_neg h]
    exact continuous_const

theorem deep_links (h : OnLinks (upper a) U V) (k : ℕ) : deepPart a k U = deepPart a k V := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases b : inner a k x
  · rw [if_pos b,if_pos b,mode_local (controlled b h) le_rfl]
  · rw [if_neg b,if_neg b]

theorem deep_gauge (a : Fin 4) (g : Site n → SU2) (k : ℕ) (U : Config n) :
    deepPart a k (gauge ∅ g U) = deepPart a k U := by
  simp only [deepPart,gauge_cell]

theorem edge_gauge (a : Fin 4) (g : Site n → SU2) (k : ℕ) (U : Config n) :
    edgePart a k (gauge ∅ g U) = edgePart a k U := by
  simp only [edgePart,gauge_cell]

#print axioms BoundaryWords.deep_cont
#print axioms BoundaryWords.edge_cont
#print axioms BoundaryWords.deep_links
#print axioms BoundaryWords.deep_gauge
#print axioms BoundaryWords.edge_gauge

end BoundaryWords
end
