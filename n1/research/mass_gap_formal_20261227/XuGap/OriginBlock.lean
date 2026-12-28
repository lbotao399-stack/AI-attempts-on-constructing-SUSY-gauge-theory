import XuGap.OriginModes
import XuGap.ComplementBlocks

/-!
# Eight origin rows and their complete coordinate order

Each chirality and each colour pair uses both spin subindices.
The order on all slots is the same one used by the vacuum.
-/

noncomputable section
open Matrix Equiv
open scoped Kronecker
namespace XuGap

abbrev OriginRest (n : ℕ) := Fin (6 * n ^ 4 - 4)

variable {n : ℕ} [NeZero n]

theorem origin_card (n : ℕ) [NeZero n] :
    Fintype.card (ChiralPair ⊕ OriginRest n) = Fintype.card (MajoranaPairs n) := by
  simp only [OriginRest, MajoranaPairs, ChiralPair, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, boxSite_count]
  have h := Nat.one_le_pow 4 n (Nat.pos_of_ne_zero (NeZero.ne n))
  omega

def originSplit (n : ℕ) [NeZero n] : (ChiralPair ⊕ OriginRest n) ≃ MajoranaPairs n :=
  Fintype.equivOfCardEq (origin_card n)

def originSlots (n : ℕ) [NeZero n] :
    (Paired ChiralPair ⊕ Paired (OriginRest n)) ≃ FullSlot n :=
  (groupedSlots (originSplit n)).trans (physicalOrder n)

theorem origin_extension (n : ℕ) [NeZero n] :
    ∃ a : (Paired ChiralPair ⊕ Paired (OriginRest n)) ≃ FullSlot n,
      ∀ k, a (Sum.inl k) = originModes n k := by
  apply extendCoordinates _ (originModes_injective _)
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (originSlots n)

def originMinor (n : ℕ) [NeZero n] :
    (Paired ChiralPair ⊕ Paired (OriginRest n)) ≃ FullSlot n :=
  (origin_extension n).choose

theorem originMinor_left (n : ℕ) [NeZero n] (k : Paired ChiralPair) :
    originMinor n (Sum.inl k) = originModes n k := (origin_extension n).choose_spec k

theorem originMinor_rows (n : ℕ) [NeZero n] :
    selectedRows (originMinor n) = coordinateRows (originModes n) := by
  unfold selectedRows coordinateRows
  rw [show (fun k => originMinor n (Sum.inl k)) = originModes n from funext (originMinor_left n)]

theorem originMinor_spin (A : CBlock ChiralPair) :
    separatedRows (originMinor n) (liftSpin n A) := by
  rintro ⟨s,c⟩ p
  have hn : ((0 : BoxSite n), c.succ) ≠ (originMinor n (Sum.inr p)).2 := by
    intro h
    let t := (originMinor n (Sum.inr p)).1
    have he : originMinor n (Sum.inl (t,c)) = originMinor n (Sum.inr p) := by
      rw [originMinor_left]
      exact Prod.ext rfl h
    cases (originMinor n).injective he
  rw [originMinor_left, originModes, liftSpin, ← Prod.eta (originMinor n (Sum.inr p)),
    kronecker_apply, Matrix.one_apply, if_neg hn, mul_zero]

theorem originMinor_charge (n : ℕ) [NeZero n] :
    separatedRows (originMinor n) (chargeForm n) := by
  rw [chargeForm, spinReal, spinGrade, liftSpin_mul, ← liftSpin_neg]
  exact originMinor_spin _

end XuGap

#print axioms XuGap.origin_card
#print axioms XuGap.origin_extension
#print axioms XuGap.originMinor_left
#print axioms XuGap.originMinor_rows
#print axioms XuGap.originMinor_spin
#print axioms XuGap.originMinor_charge
