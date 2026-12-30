import TwistedVacuum.Vectors

/-! A full matrix identity, including the signed off-diagonal blocks and both interiors. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

def packed {P J : Type} [Fintype J] (H G : Mat P) (s : J → ℝ) (v : J → P → ℂ) :
    Mat (Bool × P) :=
  fun i j =>
    if i.1 then
      if j.1 then -G i.2 j.2 else -gramEntry s v i.2 j.2
    else
      if j.1 then -gramEntry s v i.2 j.2 else H i.2 j.2

theorem high_low (hn : EvenBox n) (S : Axes) (U V : Config n) (i j : Mode n a) :
    adapted hn a S U V (true,i) (false,j) = -gramEntry (edgeSign S) edgeVector i j := by
  rw [through_entry,edge_gram]

theorem low_high (hn : EvenBox n) (S : Axes) (U V : Config n) (i j : Mode n a) :
    adapted hn a S U V (false,i) (true,j) = -gramEntry (edgeSign S) edgeVector i j := by
  rw [← adapted_hermitian hn a S U V,Matrix.star_apply,Complex.star_def,high_low,
    map_neg,gram_adjoint]

theorem packed_Wilson (hn : EvenBox n) (a : Fin 4) (S : Axes) (U V : Config n) :
    adapted hn a S U V =
      packed (restricted a S U) (restricted a S V) (edgeSign S) edgeVector := by
  ext i j
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  cases b <;> cases c
  · exact lower_entry hn S U V i j
  · exact low_high hn S U V i j
  · exact high_low hn S U V i j
  · exact upper_entry hn S U V i j

#print axioms TwistedVacuum.packed
#print axioms TwistedVacuum.high_low
#print axioms TwistedVacuum.low_high
#print axioms TwistedVacuum.packed_Wilson

end TwistedVacuum
end
