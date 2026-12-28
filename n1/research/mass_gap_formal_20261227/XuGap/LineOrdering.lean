import XuGap.PfaffianSplit
import XuGap.SourceTransport
import XuGap.PairDressing

/-!
# Calibrating a full set of quaternionic lines

The source rows are in pair order. Returning the integration variables
to physical spin-major order costs exactly the already computed shuffle
weight one. The coefficient per removed line is its charge entry.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {L P : Type*} {n : ℕ}

def lineSlots (e : (L ⊕ P) ≃ MajoranaPairs n) : (Paired L ⊕ Paired P) ≃ FullSlot n :=
  (groupedSlots e).trans (pairOrder n)

theorem label_selected (e : (L ⊕ P) ≃ MajoranaPairs n) (a : Paired L) :
    pairLabel (lineSlots e (Sum.inl a)) = e (Sum.inl a.1) := rfl

theorem label_remaining (e : (L ⊕ P) ≃ MajoranaPairs n) (b : Paired P) :
    pairLabel (lineSlots e (Sum.inr b)) = e (Sum.inr b.1) := rfl

variable [NeZero n]

theorem split_charge_separated (e : (L ⊕ P) ≃ MajoranaPairs n) :
    separatedRows (lineSlots e) (chargeForm n) := by
  rintro ⟨l,i⟩ ⟨p,j⟩
  have h := congrArg (fun A => A (e (Sum.inl l),i) (e (Sum.inr p),j)) (chargeForm_pairOrder n)
  simpa [pairedCharge, submatrix_apply] using h

theorem selected_charge [DecidableEq L] (e : (L ⊕ P) ≃ MajoranaPairs n) :
    selectedBlock (lineSlots e) (chargeForm n) =
      pairedCharge (fun l => chargeSign (e (Sum.inl l))) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have h := congrArg (fun A => A (e (Sum.inl a),i) (e (Sum.inl b),j)) (chargeForm_pairOrder n)
  simpa [pairedCharge, submatrix_apply] using h

theorem remaining_charge [DecidableEq P] (e : (L ⊕ P) ≃ MajoranaPairs n) :
    remainingBlock (lineSlots e) (chargeForm n) =
      pairedCharge (fun p => chargeSign (e (Sum.inr p))) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have h := congrArg (fun A => A (e (Sum.inr a),i) (e (Sum.inr b),j)) (chargeForm_pairOrder n)
  simpa [pairedCharge, submatrix_apply] using h

variable [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]

theorem split_charge_order (e : (L ⊕ P) ≃ MajoranaPairs n) :
    orientedPf (chargeForm n) =
      orderedPf (selectedBlock (lineSlots e) (chargeForm n)) *
      orderedPf (remainingBlock (lineSlots e) (chargeForm n)) := by
  rw [orientedPf_pairOrder, chargeForm_pairOrder, orderedPf_pairedCharge,
    selected_charge, remaining_charge, orderedPf_pairedCharge, orderedPf_pairedCharge,
    ← e.prod_comp, Fintype.prod_sum_type]

omit [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] in
theorem lineSlots_weight (e : (L ⊕ P) ≃ MajoranaPairs n) :
    permutationWeight (((groupedSlots e).trans (physicalOrder n)).symm.trans (lineSlots e)) = 1 := by
  have ha : ((groupedSlots e).trans (physicalOrder n)).symm.trans (lineSlots e) =
      (pairOrder n).permCongr (spinColourShuffle n).symm := by
    apply Equiv.ext
    intro x
    simp [lineSlots, physicalOrder, permCongr_apply]
  rw [ha, permutationWeight, Perm.sign_permCongr, Perm.sign_symm]
  exact spinColourShuffle_weight n

theorem orderedInsertion_lines (e : (L ⊕ P) ≃ MajoranaPairs n) (A : CBlock (FullSlot n)) :
    orderedInsertion e A (selectedRows (lineSlots e)) =
      orderedPf (remainingBlock (lineSlots e) A) := by
  rw [orderedInsertion_slots, sourceTop_minor, lineSlots_weight, one_mul]

end XuGap

#print axioms XuGap.label_selected
#print axioms XuGap.label_remaining
#print axioms XuGap.split_charge_separated
#print axioms XuGap.selected_charge
#print axioms XuGap.remaining_charge
#print axioms XuGap.split_charge_order
#print axioms XuGap.lineSlots_weight
#print axioms XuGap.orderedInsertion_lines
