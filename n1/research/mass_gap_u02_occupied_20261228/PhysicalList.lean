import XuGap.SlotAdjoint
import XuGap.PackedNormalization

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Original order and paired order read exactly the same slots
-/

variable {I : Type} {k : ℕ}

theorem all_by_equiv (e : Fin k ≃ I) : AllSlots (List.ofFn e) where
  nodup := List.nodup_ofFn.mpr e.injective
  covers i := List.mem_ofFn.mpr (e.surjective i)

theorem AllSlots.perm {l s : List I} (h : AllSlots l) (t : AllSlots s) : l.Perm s := by
  exact (List.perm_ext_iff_of_nodup h.nodup t.nodup).mpr
    (fun i => ⟨fun _ => t.covers i,fun _ => h.covers i⟩)

attribute [local instance] slot_nonzero
variable {n : ℕ} [NeZero n]

def physicalList (n : ℕ) : List (Slot n) := List.ofFn (slotOrder n).symm

def pairedList (n : ℕ) [NeZero n] (k : ℕ) : List (Slot n) :=
  List.ofFn (fun i : Fin k => labelAt n i.val)

omit [NeZero n] in
theorem physical_all : AllSlots (physicalList n) :=
  all_by_equiv (slotOrder n).symm

theorem paired_all : AllSlots (pairedList n (slotCount n)) := by
  have h : pairedList n (slotCount n) =
      List.ofFn ((packed n).trans (slotOrder n).symm) := by
    apply congrArg List.ofFn
    funext i
    change (slotOrder n).symm (packed n (posAt _ i.val)) = (slotOrder n).symm (packed n i)
    rw [show posAt _ i.val = i by exact Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  rw [h]
  exact all_by_equiv _

theorem paired_two (k : ℕ) :
    pairedList n (k+2) = pairedList n k ++ [labelAt n k,labelAt n (k+1)] := by
  rw [pairedList,List.ofFn_succ',List.ofFn_succ',List.concat_eq_append,
    List.concat_eq_append,List.append_assoc]
  rfl

theorem physical_paired (F G : Ket (Slot n)) (a : Bra (Slot n)) :
    formAt F G (physicalList n) a = formAt F G (pairedList n (slotCount n)) a :=
  form_perm F G (physical_all.perm paired_all) a

#print axioms XuGap.OriginalMeasure.Occupied.all_by_equiv
#print axioms XuGap.OriginalMeasure.Occupied.AllSlots.perm
#print axioms XuGap.OriginalMeasure.Occupied.physical_all
#print axioms XuGap.OriginalMeasure.Occupied.paired_all
#print axioms XuGap.OriginalMeasure.Occupied.paired_two
#print axioms XuGap.OriginalMeasure.Occupied.physical_paired

end XuGap.OriginalMeasure.Occupied
