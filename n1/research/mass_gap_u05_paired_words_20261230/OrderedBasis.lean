import LatticeMove.Move
import LatticeDag.Ordered.Bridge

/-! The contact recursion is the action of ordering on an actual free monomial. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}
open LatticeMove LatticeDag.Exchange
variable {n : ℕ} [NeZero n] (τ : Move n)

theorem order_mon (l : List (Slot n)) : order (mon l) = orderWord l := by
  let E := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)
  have he : E (mon l) = Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
    induction l with
    | nil => rw [mon_nil,map_one]; rfl
    | cons i l ih =>
      have hι : E (FreeAlgebra.ι ℂ i) = MonoidAlgebra.single (FreeMonoid.of i) (1:ℂ) := by
        simp [E,FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
      rw [mon_cons,map_mul,ih,hι]
      erw [MonoidAlgebra.single_mul_single]
      rw [one_mul]
      rfl
  rw [order,LinearMap.comp_apply]
  erw [he,Finsupp.linearCombination_single]
  rw [one_smul]
  rfl

theorem pair_move (i j : Slot n) :
    τ.sgn i.1 * τ.sgn j.1 * contact (τ.slot i) (τ.slot j) = contact i j := by
  exact congrFun (congrFun (τ.conj_liftSpin chargeSpin) i) j

def stamp (l : List (Slot n)) := (l.map fun j => τ.sgn j.1).prod

theorem stamp_cons (i : Slot n) (l : List (Slot n)) :
    stamp τ (i :: l) = τ.sgn i.1 * stamp τ l := rfl

theorem stamp_erase (l : List (Slot n)) (j : ℕ) (hj : j < l.length) :
    stamp τ l = τ.sgn l[j].1 * stamp τ (l.eraseIdx j) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons i l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [stamp_cons,List.eraseIdx_cons_succ,stamp_cons,List.getElem_cons_succ,
        ih j (by simpa using hj),mul_left_comm]

#print axioms PairedWords.order_mon
#print axioms PairedWords.pair_move
#print axioms PairedWords.stamp
#print axioms PairedWords.stamp_cons
#print axioms PairedWords.stamp_erase

end PairedWords
end
