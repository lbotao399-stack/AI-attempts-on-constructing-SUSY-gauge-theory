import GroupedPaths.FreeAccept
import OriginalActualWickGeneratedBase851

/-! The sender in the original three-list matching identifies an actual later slot. Its acceptance is determined by the prefix, including when many paths share a target. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}

def accept (i : Fin n) : SlotChoice (O := O) (P := P) i := .inr (.inr ())

def partner (i : Fin n) : SlotChoice (O := O) (P := P) i → Option (Fin n)
  | .inr (.inl v) => some v.1
  | _ => none

theorem accept_iff (i : Fin n) (d : SlotChoice (O := O) (P := P) i) :
    d = accept i ↔ generatedSlotDecoration i d = .accept := by
  rcases d with x | ⟨x | x⟩ <;>
    simp [accept, generatedSlotDecoration, actualPathChoiceKey, actualChoiceDecoration851]

theorem partner_iff (i : Fin n) (d : SlotChoice (O := O) (P := P) i) (j : Fin n) :
    partner i d = some j ↔ generatedSlotDecoration i d = .send j := by
  rcases d with x | ⟨x | x⟩ <;>
    simp [partner, generatedSlotDecoration, actualPathChoiceKey, actualChoiceDecoration851]

theorem valid_forces (d : ∀ i, SlotChoice (O := O) (P := P) i)
    (hd : actualJoinedDecorationValid432 (Function.Embedding.refl (Fin n))
      (fun i => generatedSlotDecoration i (d i))) :
    forced accept partner d := by
  obtain ⟨e, he⟩ := hd
  intro i
  rw [accept_iff]
  constructor
  · intro h
    let a : actualJoinedAcceptor432 (fun j => generatedSlotDecoration j (d j)) := ⟨i, h⟩
    obtain ⟨s, hs⟩ := e.surjective a
    have ht := he s
    rw [hs] at ht
    exact ⟨s.val, ht.2, (partner_iff _ _ _).mpr ht.1⟩
  · rintro ⟨j, _, h⟩
    have ht := (partner_iff _ _ _).mp h
    let s : actualJoinedSender432 (fun j => generatedSlotDecoration j (d j)) := ⟨j, i, ht⟩
    have hi : i = (e s).val := ActualJoinedDecoration432.send.inj
      (ht.symm.trans (he s).1)
    rw [hi]
    exact (e s).property

def price (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ) (h r : ℝ)
    (i : Fin n) (d : SlotChoice (O := O) (P := P) i) : ℝ :=
  actualPathChoiceWeight (wo i) (wp i) h d * actualPathAux851 r (actualPathChoiceKey d)

theorem price_nonneg (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ)
    {h r : ℝ} (hr : 0 < r) (ho : ∀ i x, 0 ≤ wo i x) (hp : ∀ i j x, 0 ≤ wp i j x)
    (i : Fin n) (d : SlotChoice (O := O) (P := P) i) : 0 ≤ price wo wp h r i d := by
  refine mul_nonneg (actualPathWeightNonneg _ _ h (ho i) (hp i) d) ?_
  rcases d with x | ⟨x | x⟩ <;> simp [actualPathChoiceKey, actualPathAux851, hr.le]

theorem price_accept (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ)
    (h r : ℝ) (i : Fin n) : price wo wp h r i (accept i) = r := by
  simp [price, accept, actualPathChoiceKey, actualPathChoiceWeight, actualPathAux851]

theorem price_row (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ)
    {h r s b : ℝ} (hr : 0 < r) (budget : s + b / (r*h^2) ≤ r)
    (opn : ∀ i (u : Finset (O i)), ∑ x ∈ u, wo i x ≤ s)
    (pair : ∀ i (u : Finset (Sigma (P i))), ∑ x ∈ u, wp i x.1 x.2 ≤ b)
    (i : Fin n) (u : Finset (SlotChoice (O := O) (P := P) i)) (hu : accept i ∉ u) :
    ∑ d ∈ u, price wo wp h r i d ≤ r := by
  classical
  have empty : u.toRight.toRight = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨⟩
    simpa [accept] using hu
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
    Finset.sum_sum_eq_sum_toLeft_add_sum_toRight u.toRight, empty,
    Finset.sum_empty, add_zero]
  refine le_trans (b := s + b / (r*h^2)) (add_le_add ?_ ?_) budget
  · simpa [price, actualPathChoiceWeight, actualPathAux851, actualPathChoiceKey] using
      opn i u.toLeft
  · refine le_trans ?_ (div_le_div_of_nonneg_right (pair i u.toRight.toLeft) (by positivity))
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    change wp i x.1 x.2 / h^2 * (1 / r) ≤ wp i x.1 x.2 / (r*h^2)
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.accept
#print axioms XuGap.GroupedPaths.partner
#print axioms XuGap.GroupedPaths.accept_iff
#print axioms XuGap.GroupedPaths.partner_iff
#print axioms XuGap.GroupedPaths.valid_forces
#print axioms XuGap.GroupedPaths.price
#print axioms XuGap.GroupedPaths.price_nonneg
#print axioms XuGap.GroupedPaths.price_accept
#print axioms XuGap.GroupedPaths.price_row
