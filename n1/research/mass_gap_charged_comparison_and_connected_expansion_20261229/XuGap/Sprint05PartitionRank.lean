import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card

/-! The block count is supermodular for the refinement order. -/
open scoped Classical
open Module

namespace XuGap.Sprint05

variable {V : Type*}

noncomputable def blocks [Fintype V] (P : Setoid V) : ℕ := Fintype.card (Quotient P)

def flat (P : Setoid V) : Submodule ℚ (V → ℚ) where
  carrier := {f | P ≤ Setoid.ker f}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg x y h
    change f x + g x = f y + g y
    exact congrArg₂ (· + ·) (hf h) (hg h)
  smul_mem' := by
    intro r f hf x y h
    change r • f x = r • f y
    exact congrArg (r • ·) (hf h)

noncomputable def flatEquiv (P : Setoid V) : (Quotient P → ℚ) ≃ₗ[ℚ] flat P where
  toFun f := ⟨fun x => f (Quotient.mk P x), fun _ _ h => congrArg f (Quotient.sound h)⟩
  invFun f := Quotient.lift f.val (fun _ _ h => f.property h)
  left_inv f := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V]

theorem flat_rank (P : Setoid V) : finrank ℚ (flat P) = blocks P := by
  rw [← (flatEquiv P).finrank_eq, finrank_pi]
  rfl

theorem blocks_uncross (P Q : Setoid V) :
    blocks P + blocks Q ≤ blocks (P ⊓ Q) + blocks (P ⊔ Q) := by
  have hi : flat (P ⊔ Q) = flat P ⊓ flat Q := by
    ext f
    change P ⊔ Q ≤ Setoid.ker f ↔ P ≤ Setoid.ker f ∧ Q ≤ Setoid.ker f
    exact sup_le_iff
  have hs : flat P ⊔ flat Q ≤ flat (P ⊓ Q) :=
    sup_le (fun _ hf _ _ h => hf h.1) (fun _ hf _ _ h => hf h.2)
  simp only [← flat_rank]
  rw [hi, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono hs) _

theorem blocks_refine {P Q : Setoid V} (h : P ≤ Q) : blocks Q ≤ blocks P := by
  rw [← flat_rank, ← flat_rank]
  exact Submodule.finrank_mono (show flat Q ≤ flat P from fun _ hf => le_trans h hf)

theorem blocks_discrete : blocks (⊥ : Setoid V) = Fintype.card V := by
  have h : flat (⊥ : Setoid V) = ⊤ := top_unique (fun f _ => (bot_le : (⊥ : Setoid V) ≤ Setoid.ker f))
  rw [← flat_rank, h, finrank_top, finrank_pi]

theorem blocks_pos (P : Setoid V) (r : V) : 0 < blocks P := by
  have : Nonempty (Quotient P) := ⟨Quotient.mk P r⟩
  exact Fintype.card_pos

theorem blocks_one_rel (P : Setoid V) (h : blocks P ≤ 1) (x y : V) : P x y := by
  have hs : Subsingleton (Quotient P) := Fintype.card_le_one_iff_subsingleton.mp h
  exact Quotient.exact (Subsingleton.elim (Quotient.mk P x) (Quotient.mk P y))

end XuGap.Sprint05

#print axioms XuGap.Sprint05.flat_rank
#print axioms XuGap.Sprint05.blocks_uncross
#print axioms XuGap.Sprint05.blocks_refine
#print axioms XuGap.Sprint05.blocks_discrete
#print axioms XuGap.Sprint05.blocks_pos
#print axioms XuGap.Sprint05.blocks_one_rel
