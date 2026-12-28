import XuGap.ChiralSelection
import XuGap.SourceCoordinates
import XuGap.SourceRank

/-!
# Four concrete coordinates on two marked spin lines

The zero restriction of a vector is equivalent to annihilation
by the diagonal multiplier used in the local mass. The coordinate
order keeps spin 0 followed by spin 1 inside each marked pair.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} {p q : MajoranaPairs n}

def markedPairSlots (p q : MajoranaPairs n) (k : Paired (Fin 2)) : FullSlot n :=
  pairOrder n ((if k.1 = 0 then p else q), k.2)

theorem markedPairSlots_injective (hp : p ≠ q) :
    Function.Injective (markedPairSlots p q) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have he := (pairOrder n).injective h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hp]

theorem twoBits_projector (hp : p ≠ q) :
    (pairBit p + pairBit q) * (pairBit p + pairBit q) = pairBit p + pairBit q := by
  funext a
  by_cases ha : a = p
  · subst a
    simp [pairBit, hp]
  · by_cases hb : a = q <;> simp [pairBit, ha, hb, Ne.symm hp]

theorem oneBit_projector (p : MajoranaPairs n) : pairBit p * pairBit p = pairBit p := by
  funext a
  by_cases ha : a = p <;> simp [pairBit, ha]

variable [NeZero n]

theorem pairBit_zero (x : FullSlot n → ℂ) (p : MajoranaPairs n) :
    pairDiag (pairBit p) *ᵥ x = 0 ↔ ∀ a, x (pairOrder n (p,a)) = 0 := by
  constructor
  · intro h a
    have he := congrFun h (pairOrder n (p,a))
    simpa [pairDiag, mulVec_diagonal, pairLabel_order, pairBit] using he
  · intro h
    funext i
    obtain ⟨⟨b,a⟩,rfl⟩ := (pairOrder n).surjective i
    by_cases hb : b = p <;> simp [pairDiag, mulVec_diagonal, pairLabel_order, pairBit, hb, h]

theorem twoBits_zero (x : FullSlot n → ℂ) (hp : p ≠ q) :
    pairDiag (pairBit p + pairBit q) *ᵥ x = 0 ↔ ∀ k, x (markedPairSlots p q k) = 0 := by
  constructor
  · intro h
    rintro ⟨i,a⟩
    have he := congrFun h (markedPairSlots p q (i,a))
    fin_cases i <;> simpa [pairDiag, mulVec_diagonal, markedPairSlots, pairLabel_order,
      pairBit, hp, Ne.symm hp] using he
  · intro h
    rw [pairDiag_add, add_mulVec, (pairBit_zero x p).mpr (fun a => h (0,a)),
      (pairBit_zero x q).mpr (fun a => h (1,a)), zero_add]

theorem oneBit_misses (D : CBlock (FullSlot n)) (p : MajoranaPairs n)
    (hd : 2 < Module.finrank ℂ (LinearMap.ker D.mulVecLin)) :
    ∃ x : FullSlot n → ℂ, x ≠ 0 ∧ D *ᵥ x = 0 ∧ pairDiag (pairBit p) *ᵥ x = 0 := by
  obtain ⟨x,hx,hD,hB⟩ := fewer_rows_invisible D
    (coordinateRows (fun a => pairOrder n (p,a))) (by rwa [Fintype.card_fin])
  refine ⟨x,hx,hD,(pairBit_zero _ _).mpr fun a => ?_⟩
  have he := congrFun hB a
  simpa [coordinateRows, mulVec, dotProduct, Matrix.one_apply] using he

end XuGap

#print axioms XuGap.markedPairSlots_injective
#print axioms XuGap.twoBits_projector
#print axioms XuGap.oneBit_projector
#print axioms XuGap.pairBit_zero
#print axioms XuGap.twoBits_zero
#print axioms XuGap.oneBit_misses
