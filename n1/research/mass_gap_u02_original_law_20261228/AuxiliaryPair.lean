import XuGap.JointAction

/-!
# A purely auxiliary appended row against either copy

The second component represents a Majorana equation for minus charge.
There is no inverse of the physical matrix.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} {I : Type*}

theorem jointRows_two (B F : Matrix (Fin k) I ℂ) (u w g f : I → ℂ) :
    jointRows (appendedRows B u w) (appendedRows F g f) =
      appendedRows (jointRows B F) (Sum.elim u g) (Sum.elim w f) := by
  ext i a
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro j
    cases a <;> simp [appendedRows,jointRows]
  intro j
  fin_cases j <;> cases a <;> simp [appendedRows,jointRows]

theorem jointRows_change (B F : Matrix (Fin k) I ℂ) (u g : I → ℂ) (j : Fin k) :
    (jointRows B F).updateRow j (Sum.elim u g) =
      jointRows (B.updateRow j u) (F.updateRow j g) := by
  ext i a
  cases a <;> simp [jointRows,updateRow_apply]

def auxiliaryVector (f : Slot n → ℂ) : Slot n ⊕ Slot n → ℂ :=
  Sum.elim 0 (-(charge *ᵥ f))

theorem auxiliary_equation [NeZero n] (A : Op n) (f : Slot n → ℂ) :
    auxiliaryVector f ᵥ* jointForm A (-charge) = Sum.elim (0 : Slot n → ℂ) f := by
  have hl : auxiliaryVector f ∘ Sum.inl = 0 := rfl
  have hr : auxiliaryVector f ∘ Sum.inr = -(charge *ᵥ f) := rfl
  rw [jointForm,vecMul_fromBlocks,hl,hr,zero_vecMul,vecMul_zero,zero_add,zero_vecMul,zero_add,
    neg_vecMul,vecMul_neg,neg_neg,← vecMul_transpose,vecMul_vecMul,tuple_charge_orthogonal,
    vecMul_one]

theorem auxiliary_contact (u g f : Slot n → ℂ) :
    Sum.elim u g ⬝ᵥ auxiliaryVector f = -(g ⬝ᵥ (charge *ᵥ f)) := by
  simp [dotProduct,Fintype.sum_sum_type,auxiliaryVector]

theorem auxiliary_split (o : I ≃ Fin n) (hn : 0 < n) [Fintype I] [DecidableEq I]
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) (u v w : I → ℂ) :
    slotWord o A (appendedRows B u (v+w)) =
      slotWord o A (appendedRows B u v) + slotWord o A (appendedRows B u w) := by
  have h := (inSlot o hn A (appendedRows B u v) (Fin.natAdd k (1:Fin 2))).map_add v w
  simpa only [inSlot,LinearMap.coe_mk,AddHom.coe_mk,appendedRows_update] using h

end XuGap

#print axioms XuGap.jointRows_two
#print axioms XuGap.jointRows_change
#print axioms XuGap.auxiliary_equation
#print axioms XuGap.auxiliary_contact
#print axioms XuGap.auxiliary_split
