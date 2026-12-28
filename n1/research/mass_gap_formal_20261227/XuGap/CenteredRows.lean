import XuGap.RawPairInsertion
import XuGap.MarkedCoordinates

/-!
# The two centered bilinears in the original Berezin row order

The plus charge on a single spin pair is minus one. Consequently the
two subtractions in the mass polynomial contribute plus signs when
expressed as physical coordinate insertions.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {n : ℕ}

def lineRows {L : Type*} (p : L → MajoranaPairs n) : Matrix (Paired L) (FullSlot n) ℂ :=
  coordinateRows (fun k => pairOrder n (p k.1,k.2))

def chooseLines (p q : MajoranaPairs n) (a : Fin 2) := if a = 0 then p else q

theorem chooseLines_injective {p q : MajoranaPairs n} (h : p ≠ q) :
    Function.Injective (chooseLines p q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chooseLines, h, Ne.symm h]

variable [NeZero n] {P L : Type*} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]
    {D : CBlock (FullSlot n)}

theorem dressedPf_lines (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (L ⊕ P) ≃ MajoranaPairs n) (p : L → MajoranaPairs n) (hp : Function.Injective p)
    (r : MajoranaPairs n → ℝ) (hl : ∀ a, r (p a) = 0) (hr : ∀ b, (∀ a, b ≠ p a) → r b = 1) :
    dressedPf D r =
      (∏ a, chargeSign (p a)) * orderedInsertion e (chargeForm n * D) (lineRows p) := by
  have he := Fintype.card_congr e
  rw [Fintype.card_sum] at he
  obtain ⟨u,hu⟩ := extendCoordinates p hp he
  have h₁ (a : L) : r (u (Sum.inl a)) = 0 := by rw [hu, hl]
  have h₂ (b : P) : r (u (Sum.inr b)) = 1 := by
    apply hr
    intro a
    rw [← hu]
    simp
  have hw : selectedRows (lineSlots u) = lineRows p := by
    have hk : (fun k => lineSlots u (Sum.inl k)) =
        (fun k : Paired L => pairOrder n (p k.1,k.2)) := by
      funext k
      rw [← hu]
      rfl
    rw [selectedRows, hk]
    rfl
  rw [dressedPf_insertion hc u r h₁ h₂, hw, orderedInsertion_independent u e]
  simp only [hu]

theorem singleRaw_rows (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (Fin 1 ⊕ P) ≃ MajoranaPairs n) {p : MajoranaPairs n} (hp : p.1.2 = 0) :
    singleRawPf D p = -orderedInsertion e (chargeForm n * D) (lineRows (fun _ => p)) := by
  have hi : Function.Injective (fun _ : Fin 1 => p) := fun _ _ _ => Subsingleton.elim _ _
  rw [singleRawPf, dressedPf_lines hc e _ hi _ (fun _ => by simp [pairStretch])
    (fun b hb => by simp [pairStretch,hb 0])]
  simp [chargeSign,hp]

theorem doubleRaw_rows (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (Fin 2 ⊕ P) ≃ MajoranaPairs n) {p q : MajoranaPairs n} (hp : validPlusPair p q) :
    doubleRawPf D p q = orderedInsertion e (chargeForm n * D) (lineRows (chooseLines p q)) := by
  have hl (a : Fin 2) : (pairStretch p 0 * pairStretch q 0) (chooseLines p q a) = 0 := by
    fin_cases a <;> simp [pairStretch, chooseLines]
  have hr (b : MajoranaPairs n) (hb : ∀ a, b ≠ chooseLines p q a) :
      (pairStretch p 0 * pairStretch q 0) b = 1 := by
    have h₀ : b ≠ p := hb 0
    have h₁ : b ≠ q := hb 1
    simp [pairStretch,h₀,h₁]
  rw [doubleRawPf, dressedPf_lines hc e _ (chooseLines_injective hp.1) _ hl hr]
  simp [Fin.prod_univ_two, chargeSign, chooseLines, hp.2.1, hp.2.2]

theorem centeredPair_rows (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (Fin 1 ⊕ L) ≃ MajoranaPairs n) (f : (Fin 2 ⊕ P) ≃ MajoranaPairs n)
    {p q : MajoranaPairs n} (hp : validPlusPair p q) :
    centeredPairPf D p q =
      orderedInsertion f (chargeForm n * D) (lineRows (chooseLines p q)) +
      orderedInsertion e (chargeForm n * D) (lineRows (fun _ => p)) +
      orderedInsertion e (chargeForm n * D) (lineRows (fun _ => q)) + chargePf D := by
  rw [centeredPairPf, doubleRaw_rows hc f hp, singleRaw_rows hc e hp.2.1,
    singleRaw_rows hc e hp.2.2, sub_neg_eq_add, sub_neg_eq_add]

end XuGap

#print axioms XuGap.chooseLines_injective
#print axioms XuGap.dressedPf_lines
#print axioms XuGap.singleRaw_rows
#print axioms XuGap.doubleRaw_rows
#print axioms XuGap.centeredPair_rows
