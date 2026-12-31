import XuGap.Sprint01ChargeSelection
import XuGap.LeftDeletion
import LatticeDag.Ordered.Bridge
import LatticeDag.Exchange

/-! Map the original free fields to their exterior letters before taking the undivided Berezin functional. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n : ℕ}

/-- The exterior quotient sends each actual field coordinate to its unit row. -/
def exterior (n : ℕ) : Obs n →ₐ[ℂ] Bra (Slot n) :=
  FreeAlgebra.lift ℂ fun i => gen (unitRow i)

theorem exterior_letter (i : Slot n) :
    exterior n (FreeAlgebra.ι ℂ i) = gen (unitRow i) := by
  rw [exterior, FreeAlgebra.lift_ι_apply]

theorem exterior_mon [NeZero n] (l : List (Slot n)) :
    exterior n (Exchange.mon l) = letters (l.map unitRow) := by
  induction l with
  | nil => rw [Exchange.mon_nil, map_one]; rfl
  | cons i l ih =>
    rw [Exchange.mon_cons, map_mul, exterior_letter, ih, List.map_cons, letters_cons]

theorem letters_slots (l : List (Slot n)) :
    letters (l.map unitRow) = blade (unitRow ∘ l.get) := by
  rw [← letters_blade, ← List.map_ofFn, List.ofFn_get]

variable [NeZero n]

theorem read_mon (U : Config n) (l : List (Slot n)) :
    berezin U 0 (Exchange.mon l) = original U (exterior n (Exchange.mon l)) := by
  rw [Exchange.berezin_mon, exterior_mon, letters_slots, original, field_read]
  congr 1
  funext j i
  exact (Pi.single_apply _ _ _).symm

theorem read (U : Config n) (P : Obs n) :
    berezin U 0 P = original U (exterior n P) := by
  induction Exchange.mem_mon P using Submodule.span_induction with
  | mem x hx => obtain ⟨l,rfl⟩ := hx; exact read_mon U l
  | zero => simp only [map_zero]
  | add _ _ _ _ h g => rw [map_add, map_add, map_add, h, g]
  | smul a _ _ h => rw [map_smul, map_smul, map_smul, h]

end OrderedIndex

#print axioms OrderedIndex.exterior_letter
#print axioms OrderedIndex.exterior_mon
#print axioms OrderedIndex.letters_slots
#print axioms OrderedIndex.read_mon
#print axioms OrderedIndex.read
