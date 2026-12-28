import XuGap.LineOrdering
import XuGap.ChiralSelection

/-!
# A unit local mass is exactly the raw Berezin insertion

The set of pairs can have any size and the complementary block
can be singular. The factor multiplying the ordered insertion
is the product of the charge entries on the chosen pairs.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {L P : Type*}

theorem dressedEntry (D : CBlock (FullSlot n)) (r : MajoranaPairs n → ℝ)
    (i j : FullSlot n) :
    (chargeForm n * dressPairs D r) i j =
      chargeForm n i j +
      (r (pairLabel i) : ℂ) * ((chargeForm n * D) i j - chargeForm n i j) *
        (r (pairLabel j) : ℂ) := by
  rw [dressPairs, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← pairDiag_charge, mul_assoc _ (chargeForm n),
    mul_sub, mul_one, pairDiag_transpose, add_apply, pairDiag, mul_diagonal, diagonal_mul, sub_apply]

theorem dressRows (D : CBlock (FullSlot n)) (e : (L ⊕ P) ≃ MajoranaPairs n)
    (r : MajoranaPairs n → ℝ) (hl : ∀ a, r (e (Sum.inl a)) = 0) :
    separatedRows (lineSlots e) (chargeForm n * dressPairs D r) := by
  intro a b
  rw [dressedEntry, label_selected, hl, split_charge_separated e a b]
  simp

theorem dressSelected (D : CBlock (FullSlot n)) (e : (L ⊕ P) ≃ MajoranaPairs n)
    (r : MajoranaPairs n → ℝ) (hl : ∀ a, r (e (Sum.inl a)) = 0) :
    selectedBlock (lineSlots e) (chargeForm n * dressPairs D r) =
    selectedBlock (lineSlots e) (chargeForm n) := by
  ext a b
  simp [selectedBlock, dressedEntry, label_selected, hl]

theorem dressRemaining (D : CBlock (FullSlot n)) (e : (L ⊕ P) ≃ MajoranaPairs n)
    (r : MajoranaPairs n → ℝ) (hr : ∀ a, r (e (Sum.inr a)) = 1) :
    remainingBlock (lineSlots e) (chargeForm n * dressPairs D r) =
    remainingBlock (lineSlots e) (chargeForm n * D) := by
  ext a b
  simp [remainingBlock, dressedEntry, label_remaining, hr]

variable [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]

theorem dressedPf_insertion {D : CBlock (FullSlot n)} (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (L ⊕ P) ≃ MajoranaPairs n) (r : MajoranaPairs n → ℝ)
    (hl : ∀ a, r (e (Sum.inl a)) = 0) (hr : ∀ a, r (e (Sum.inr a)) = 1) :
    dressedPf D r =
      (∏ l, chargeSign (e (Sum.inl l))) *
        orderedInsertion e (chargeForm n * D) (selectedRows (lineSlots e)) := by
  have ha : (chargeForm n * dressPairs D r)ᵀ = -(chargeForm n * dressPairs D r) := by
    rw [transpose_mul, chargeForm_transpose, mul_neg, dressPairs_charge hc]
  have hn : orientedPf (chargeForm n) ≠ 0 := by
    rw [orientedPf_chargeForm]
    exact pow_ne_zero _ (by norm_num)
  rw [dressedPf, chargePf, orientedPf_split (lineSlots e) _ (chargeForm n) ha
    chargeForm_transpose (dressRows D e r hl) (split_charge_separated e) (split_charge_order e) hn,
    dressSelected D e r hl, dressRemaining D e r hr, selected_charge,
    orderedPf_pairedCharge, orderedInsertion_lines]

end XuGap

#print axioms XuGap.dressedEntry
#print axioms XuGap.dressRows
#print axioms XuGap.dressSelected
#print axioms XuGap.dressRemaining
#print axioms XuGap.dressedPf_insertion
