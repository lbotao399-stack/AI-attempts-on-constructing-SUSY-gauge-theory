import PairedWords.Smeared
import PairedWords.Reverse
import PairedWords.Polynomial

/-! Physical order means reversing the row list after reflecting each field. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

structure Observable (n : ℕ) (a : Fin 4) (J : Type) where
  coeff : J → Config n → ℂ
  rows : J → List (TestRow n a)

def embed (b : Bool) (O : Observable n a J) : Poly n a J :=
  ⟨O.coeff,fun j => (O.rows j).map (expand b)⟩

def ordered (b : Bool) (O : Observable n a J) (U : Config n) : A :=
  ∑ j, O.coeff j U • ((O.rows j).map (smear F b)).prod

def reversed [NeZero n] (b : Bool) (O : Observable n a J) (U : Config n) : A :=
  ∑ j, conj (O.coeff j (mirror a U)) • ((O.rows j).map (theta F b)).reverse.prod

theorem front_ordered (b : Bool) (O : Observable n a J) (U : Config n) :
    front (embed b O) F U = ordered F b O U := by
  have h : oneRow F ∘ (expand (n := n) (a := a) b) = smear F b := funext (read_expand F b)
  simp only [front,ordered,embed,listOp,List.map_map,h]

theorem reverse_row (h : Filled F occupation) (b : Bool) (w : List (TestRow n a)) :
    (w.map (theta F b)).reverse.prod =
      eta (oddList (w.map (expand b))) • antiOp F (w.map (expand b)) := by
  rw [map_parity,antiOp,List.map_map]
  exact reverse_phase _ _ (ac_reflected F h b) (theta_expand F b) w

theorem rear_reversed [NeZero n] (h : Filled F occupation) (b : Bool)
    (O : Observable n a J) (U : Config n) :
    rear (embed b O) F U = reversed F b O U := by
  simp only [rear,reversed,embed,reverse_row F h]

#print axioms PairedWords.Observable
#print axioms PairedWords.embed
#print axioms PairedWords.ordered
#print axioms PairedWords.reversed
#print axioms PairedWords.front_ordered
#print axioms PairedWords.reverse_row
#print axioms PairedWords.rear_reversed

end PairedWords
end
