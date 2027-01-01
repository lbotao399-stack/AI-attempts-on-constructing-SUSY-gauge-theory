import BoundaryWords.Range

/-! The complete interface insertion, with no discarded tail, depends only on links in a finite strip. -/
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

theorem exact_strip (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) :
    surface a u d U = thin a u d (d+1) U := by
  unfold surface thin modeSum
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have e : Nat.dist i j < d+1 := by unfold Nat.dist; omega
  rw [shortPart,if_pos e]

theorem strip_local (e : alongFaces a (2*(d+1)) U V) (u : ℝ) :
    surface a u d U = surface a u d V := by
  rw [exact_strip,thin_local e,← exact_strip]

#print axioms BoundaryWords.exact_strip
#print axioms BoundaryWords.strip_local

end BoundaryWords
end
