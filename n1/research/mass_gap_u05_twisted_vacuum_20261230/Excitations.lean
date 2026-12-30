import TwistedVacuum.Vacant
import TwistedVacuum.EmptyState
import TwistedVacuum.PairPolynomial

/-! The two independent excitation channels for every site and color. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

abbrev PairIndex (n : ℕ) := Seat n × Bool

def excite : PairIndex n → Mat (State (Slot n))
  | (i,false) => unfill i
  | (i,true) => pairMinus i

def restorePair (i : PairIndex n) := (excite i)ᴴ

theorem restore_false (i : Seat n) : restorePair (i,false) = pairPlus i := unfill_star i

theorem restore_true (i : Seat n) :
    restorePair (i,true) = -twoActs false (seat 2 i) (seat 3 i) :=
  two_star true

theorem excite_commute (i j : PairIndex n) : Commute (excite i) (excite j) := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · exact (two_same false (seat 0 i) (seat 1 i) (seat 0 j) (seat 1 j)).neg_left.neg_right
  · exact (pair_other j i).symm
  · exact pair_other i j
  exact two_same true _ _ _ _

theorem excite_nil (i : PairIndex n) : excite i * excite i = 0 := by
  rcases i with ⟨i,_|_⟩
  · exact (occupied_orientation n).down i
  exact two_nil true _ _

theorem restore_separate (i j : PairIndex n) (h : i ≠ j) :
    Commute (restorePair i) (excite j) := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · rw [restore_false]
    exact (occupied_orientation n).uv i j (fun e => h (by rw [e]))
  · rw [restore_false]
    exact two_same true _ _ _ _
  · rw [restore_true]
    exact (two_same false (seat 2 i) (seat 3 i) (seat 0 j) (seat 1 j)).neg_left.neg_right
  rw [restore_true]
  have he : i ≠ j := fun e => h (by rw [e])
  exact ((commutes_two false true _ _ _ (.inr (seat_ne he 2 2))
    (.inr (seat_ne he 2 3))).mul_left
    (commutes_two false true _ _ _ (.inr (seat_ne he 3 2))
    (.inr (seat_ne he 3 3)))).neg_left

#print axioms TwistedVacuum.PairIndex
#print axioms TwistedVacuum.excite
#print axioms TwistedVacuum.restorePair
#print axioms TwistedVacuum.restore_false
#print axioms TwistedVacuum.restore_true
#print axioms TwistedVacuum.excite_commute
#print axioms TwistedVacuum.excite_nil
#print axioms TwistedVacuum.restore_separate

end TwistedVacuum
end
