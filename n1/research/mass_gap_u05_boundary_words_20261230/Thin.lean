import BoundaryWords.Surface

/-! Retention of short ranges uses the original double sum with a condition on the difference of the two indices. -/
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
variable {l : ℕ}

def shortPart (a : Fin 4) (l k : ℕ) (U : Config n) :=
  if k < l then edgePart a k U else 0

def thin (a : Fin 4) (u : ℝ) (d l : ℕ) (U : Config n) :=
  u/2 * modeSum d (shortPart a l) U

theorem short_cont (a : Fin 4) (l k : ℕ) :
    Continuous (shortPart (n:=n) a l k) := by
  unfold shortPart
  split
  · exact edge_cont _ _
  · exact continuous_const

theorem thin_cont (a : Fin 4) (u : ℝ) (d l : ℕ) :
    Continuous (thin (n:=n) a u d l) :=
  continuous_const.mul (modeSum_cont (short_cont a l) d)

theorem thin_error (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u)
    (a : Fin 4) (d l : ℕ) :
    |surface a u d U - thin a u d l U| ≤ 3072*u*(n:ℝ)^3 * fading^l := by
  unfold surface thin
  rw [← mul_sub,modeSum_sub]
  have b : 0 ≤ 384 * (n:ℝ)^3 * fading^l := by unfold fading; positivity
  have h (k : ℕ) : radius^k * |edgePart a k U - shortPart a l k U| ≤
      384 * (n:ℝ)^3 * fading^l := by
    by_cases e : k < l
    · simpa [shortPart,e] using b
    · rw [shortPart,if_neg e,sub_zero]
      exact edge_tail hn s _ (le_of_not_gt e)
  exact (bounded_average (F:=fun k V => edgePart a k V - shortPart a l k V) b h hu d).trans
    (le_of_eq (by ring))

#print axioms BoundaryWords.shortPart
#print axioms BoundaryWords.thin
#print axioms BoundaryWords.short_cont
#print axioms BoundaryWords.thin_cont
#print axioms BoundaryWords.thin_error

end BoundaryWords
end
