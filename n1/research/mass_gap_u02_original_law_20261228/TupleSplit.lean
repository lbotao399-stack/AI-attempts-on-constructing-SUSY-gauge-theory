import XuGap.TupleOrder

/-!
# Consecutive row and pair ranks for the actual ordered exponential

All modular indices of the original formula reduce to indices in
range. This includes zero sources and the completely filled word.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

theorem fits_slotCount (n k : ℕ) :
    (k ≤ slotCount n ∧ (slotCount n - k) % 2 = 0) ↔ fitsDegree n k := by
  rw [slotCount_eq,fitsDegree]
  omega

theorem slotCount_pos (n : ℕ) [NeZero n] : 0 < slotCount n := by
  rw [slotCount_eq]
  have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  positivity

variable {n k : ℕ} [NeZero n]

def tuplePairSplit (h : fitsDegree n k) :
    (Fin (k/2) ⊕ Fin ((slotCount n-k)/2)) ≃ MajoranaPairs n :=
  (finSumFinEquiv.trans (finCongr (show k/2 + (slotCount n-k)/2 = 6*n^4 by
    rw [slotCount_eq]; unfold fitsDegree at h; omega))).trans (pairLex n).symm

def tupleAt (n : ℕ) [NeZero n] (j : ℕ) : Fin (slotCount n) :=
  ⟨j % slotCount n,Nat.mod_lt _ (slotCount_pos n)⟩

theorem tupleAt_rank {j : ℕ} (a : Fin (slotCount n)) (h : a.val = j) : tupleAt n j = a := by
  subst j
  exact Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem tupleAt_row (h : fitsDegree n k) (a : Fin (k/2)) (i : Fin 2) :
    tupleAt n (consecutiveRows h (a,i)).val =
    physicalLex n (groupedSlots (tuplePairSplit h) (Sum.inl (a,i))) := by
  apply tupleAt_rank
  rw [groupedSlots_inl,physicalLex_rank,consecutiveRows_rank,tuplePairSplit,trans_apply,
    Equiv.apply_symm_apply,trans_apply,finSumFinEquiv_apply_left]
  rfl

theorem tupleAt_pair (h : fitsDegree n k) (b : Fin ((slotCount n-k)/2)) (i : Fin 2) :
    tupleAt n (k + 2*b.val + i.val) =
    physicalLex n (groupedSlots (tuplePairSplit h) (Sum.inr (b,i))) := by
  apply tupleAt_rank
  rw [groupedSlots_inr,physicalLex_rank,tuplePairSplit,trans_apply,
    Equiv.apply_symm_apply,trans_apply,finSumFinEquiv_apply_right]
  change i.val + 2 * (k/2 + b.val) = _
  have := h.1
  omega

theorem rowCoefficient_split (h : fitsDegree n k)
    (A : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ) :
    rowCoefficient A B =
      orderedInsertion (tuplePairSplit h) A (B.submatrix (consecutiveRows h) id) := by
  rw [rowCoefficient,dif_pos h]
  generalize tuplePairSplit h = e
  generalize he : (slotCount n - k) / 2 = r at e
  have hr : r = 6*n^4-k/2 := by
    rw [slotCount_eq] at he
    unfold fitsDegree at h
    omega
  clear he
  subst r
  exact orderedInsertion_independent _ _ _ _

end XuGap

#print axioms XuGap.fits_slotCount
#print axioms XuGap.slotCount_pos
#print axioms XuGap.tupleAt_rank
#print axioms XuGap.tupleAt_row
#print axioms XuGap.tupleAt_pair
#print axioms XuGap.rowCoefficient_split
