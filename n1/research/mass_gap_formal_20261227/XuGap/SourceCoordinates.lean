import XuGap.KernelMinor

/-!
# Extending a given list of distinct coordinates

The complement can be enumerated arbitrarily. Its order affects
the minor sign and the Pfaffian by the same factor.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

theorem extendCoordinates (s : K → I) (hs : Function.Injective s)
    (hc : Fintype.card K + Fintype.card J = Fintype.card I) :
    ∃ a : (K ⊕ J) ≃ I, ∀ k, a (Sum.inl k) = s k := by
  classical
  let p := fun i => i ∈ Set.range s
  let f : K ≃ {i // p i} := Equiv.ofInjective s hs
  let b := Equiv.sumCompl p
  have h := Fintype.card_congr b
  rw [Fintype.card_sum, ← Fintype.card_congr f] at h
  let g : J ≃ {i // ¬p i} := Fintype.equivOfCardEq (Nat.add_left_cancel (hc.trans h.symm))
  exact ⟨(Equiv.sumCongr f g).trans b, fun _ => rfl⟩

def coordinateRows [DecidableEq I] (s : K → I) : Matrix K I ℂ :=
  (1 : CBlock I).submatrix s id

variable {P : Type*} [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]

theorem sourceTop_saturates (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (ha : Aᵀ = -A)
    (s : K → I) (hi : Function.Injective s) (hs : readsKernel A s) :
    sourceTop e A (coordinateRows s) ≠ 0 := by
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum] at hc
  obtain ⟨a,he⟩ := extendCoordinates s hi hc
  have hw : (fun k => a (Sum.inl k)) = s := funext he
  rw [← hw, show coordinateRows (fun k => a (Sum.inl k)) = selectedRows a by rfl]
  exact minor_saturates e a A ha (by rw [hw]; exact hs)

end XuGap

#print axioms XuGap.extendCoordinates
#print axioms XuGap.sourceTop_saturates
