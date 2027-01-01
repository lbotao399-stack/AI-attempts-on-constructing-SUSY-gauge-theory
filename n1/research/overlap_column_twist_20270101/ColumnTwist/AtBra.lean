import ColumnTwist.Counter
import PairedWords.WickOrder
import OrderedIndex.Site
import TwistedVacuum.Occupation

/-! Evaluation on the original filled bra. The full ordered word intertwines after the bra is applied, with any right factor. No vacuum coefficient is divided out. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
open OrderedIndex LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
namespace ColumnTwist

variable {n : ℕ}

abbrev vacuumF (n : ℕ) := bitFermions (occupation (n := n))

theorem read_centered (r : State (Slot n)) (P : Obs n) :
    turn (readObs (bitFermions r) false P) =
    readObs (bitFermions r) false (twist n Complex.I P) := by
  induction P using FreeAlgebra.induction with
  | grade0 z => simp only [AlgHom.commutes]
  | grade1 i => rw [read_slot,centered,quarter_letter,map_smul,read_slot]
  | add P Q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul P Q a b => rw [map_mul,map_mul,a,b,map_mul,map_mul]

variable [NeZero n]

theorem rotate_contact (P : Obs n) (K : Mat (State (Slot n))) :
    (vacuumF n).vacuum (turn (readObs (vacuumF n) true (order P)) * K) =
    (vacuumF n).vacuum (readObs (vacuumF n) true (order (twist n Complex.I P)) * K) := by
  have move (M : Mat (State (Slot n))) :
      (vacuumF n).vacuum (turn M * K) =
      (vacuumF n).vacuum (M * turn (turn (turn K))) := by
    have e := fixed_read (M * turn (turn (turn K))) occupation
    rw [map_mul,turn_four] at e
    exact e
  rw [move,contact_reading _ (bit_filled _),← move,read_centered,
    contact_reading _ (bit_filled _)]

theorem contact_at (a : ℝ) (U : Config n) (x : Site n) (P : Raw)
    (K : Mat (State (Slot n))) :
    (vacuumF n).vacuum (turn (readObs (vacuumF n) true (order (polyAt a U x P))) * K) =
    (vacuumF n).vacuum
      (readObs (vacuumF n) true (order (polyAt a U x (rawQuarter P))) * K) := by
  rw [rotate_contact,quarter_site]

end ColumnTwist

#print axioms ColumnTwist.read_centered
#print axioms ColumnTwist.rotate_contact
#print axioms ColumnTwist.contact_at
