import TwistedVacuum.Refill
import TwistedVacuum.Ket

/-! One pair of positive chirality modes and one pair of negative chirality modes per site and color. -/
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

abbrev Seat (n : ℕ) := Site n × Fin 3

def seat (b : Fin 4) (i : Seat n) : Slot n := (i.1,b,i.2)

def pairPlus (i : Seat n) := twoActs true (seat 0 i) (seat 1 i)

def pairMinus (i : Seat n) := twoActs true (seat 2 i) (seat 3 i)

def unfill (i : Seat n) := -twoActs false (seat 0 i) (seat 1 i)

def seats (n : ℕ) := (Finset.univ : Finset (Seat n)).toList

def emptyProduct (n : ℕ) := ((seats n).map unfill).prod

def allPair (n : ℕ) := ∑ i : Seat n, (pairPlus i + pairMinus i)

theorem seat_ne {i j : Seat n} (h : i ≠ j) (b c : Fin 4) : seat b i ≠ seat c j := by
  intro he
  exact h (congrArg (fun k : Slot n => (k.1,k.2.2)) he)

theorem seat_spin (i j : Seat n) {b c : Fin 4} (h : b ≠ c) : seat b i ≠ seat c j :=
  fun he => h (congrArg (fun k : Slot n => k.2.1) he)

theorem occupied_orientation (n : ℕ) :
    Oriented (bitFermions (occupation (n := n))).vacuum pairPlus unfill where
  up i := two_nil _ _ _
  down i := by rw [unfill,neg_mul_neg,two_nil]
  uu _ _ _ := two_same _ _ _ _ _
  vv i j _ := (two_same false (seat 0 i) (seat 1 i) (seat 0 j) (seat 1 j)).neg_left.neg_right
  uv i j h := ((commutes_two true false _ _ _ (.inr (seat_ne h 0 0))
      (.inr (seat_ne h 0 1))).mul_left
    (commutes_two true false _ _ _ (.inr (seat_ne h 1 0))
      (.inr (seat_ne h 1 1)))).neg_right
  refill i := refill_pair occupation (seat_spin i i (show (0 : Fin 4) ≠ 1 by decide)) rfl rfl

theorem pair_other (i j : Seat n) : Commute (pairMinus i) (unfill j) :=
  ((commutes_two true false (seat 2 i) (seat 0 j) (seat 1 j)
    (.inr (seat_spin i j (by decide))) (.inr (seat_spin i j (by decide)))).mul_left
   (commutes_two true false (seat 3 i) (seat 0 j) (seat 1 j)
    (.inr (seat_spin i j (by decide))) (.inr (seat_spin i j (by decide))))).neg_right

#print axioms TwistedVacuum.Seat
#print axioms TwistedVacuum.seat
#print axioms TwistedVacuum.pairPlus
#print axioms TwistedVacuum.pairMinus
#print axioms TwistedVacuum.unfill
#print axioms TwistedVacuum.seats
#print axioms TwistedVacuum.emptyProduct
#print axioms TwistedVacuum.allPair
#print axioms TwistedVacuum.seat_ne
#print axioms TwistedVacuum.seat_spin
#print axioms TwistedVacuum.occupied_orientation
#print axioms TwistedVacuum.pair_other

end TwistedVacuum
end
