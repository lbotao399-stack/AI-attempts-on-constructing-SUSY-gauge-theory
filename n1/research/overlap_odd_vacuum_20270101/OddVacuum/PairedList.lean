import OddVacuum.MassRow

/-! A tuple uses the same-site partner determined by the physical charge matrix. Order is fixed before taking the gauge average. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Exchange

variable {n : ℕ} [NeZero n]

def pairs : List (Slot n) → List (Slot n)
  | [] => []
  | x :: xs => [x,mate x] ++ pairs xs

omit [NeZero n] in
theorem pairs_length (xs : List (Slot n)) : (pairs xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pairs,List.length_append,ih]; simp; omega

theorem twist_pairs (xs : List (Slot n)) :
    twist n Complex.I (mon (pairs xs)) = (-1:ℂ)^xs.length • mon (pairs xs) := by
  induction xs with
  | nil => simp [pairs,mon]
  | cons x xs ih =>
    rw [pairs,mon_append,map_mul,minus_pair,ih,List.length_cons,pow_succ',mul_smul,
      neg_one_smul,neg_mul,mul_smul_comm]

theorem pair_slots (n : ℕ) [NeZero n] :
    (Fintype.card (Slot n) : ℝ) / 2 = 6*(n:ℝ)^4 := by
  simp [Slot,Site,Fintype.card_fun,ZMod.card]
  ring

end OddVacuum

#print axioms OddVacuum.pairs_length
#print axioms OddVacuum.twist_pairs
#print axioms OddVacuum.pair_slots
