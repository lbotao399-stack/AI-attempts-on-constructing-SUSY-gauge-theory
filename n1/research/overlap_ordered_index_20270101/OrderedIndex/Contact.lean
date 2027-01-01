import OrderedIndex.Exterior
import XuGap.ContactRecursion
import XuGap.CenteredFields

/-! The same head recursion, including every repeated coordinate and its position sign. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n : ℕ}

theorem erase_slots (i : Slot n) (l : List (Slot n)) :
    leftErase (unitRow i ᵥ* charge) (letters (l.map unitRow)) =
      ∑ j : Fin l.length, ((-1 : ℂ) ^ j.val * Ordered.contact i l[j]) •
        letters ((l.eraseIdx j.val).map unitRow) := by
  rw [leftErase_sum]
  refine Fintype.sum_equiv (finCongr (show (l.map unitRow).length = l.length from List.length_map _)) _ _ ?_
  intro j
  simp only [List.get_eq_getElem, List.getElem_map, List.eraseIdx_map, finCongr_apply,
    Fin.coe_cast, unitRow, Matrix.single_one_vecMul, dotProduct_single, mul_one, Ordered.contact]
  rfl

variable [NeZero n]

theorem order_exterior (l : List (Slot n)) :
    exterior n (orderWord l) =
      sourceAction (Occupied.contact n) (letters (l.map unitRow)) := by
  induction l using orderWord.induct with
  | case1 =>
    rw [orderWord, map_one]
    exact (contact_shear.empty).symm
  | case2 i l ih er =>
    rw [orderWord, map_sub, map_mul, exterior_letter, ih, List.map_cons, letters_cons,
      contact_shear.prepend, erase_slots, map_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, er]

theorem ordered_read (U : Config n) (l : List (Slot n)) :
    berezin U 0 (orderWord l) = centeredField U (letters (l.map unitRow)) := by
  rw [read, order_exterior]
  rfl

end OrderedIndex

#print axioms OrderedIndex.erase_slots
#print axioms OrderedIndex.order_exterior
#print axioms OrderedIndex.ordered_read
