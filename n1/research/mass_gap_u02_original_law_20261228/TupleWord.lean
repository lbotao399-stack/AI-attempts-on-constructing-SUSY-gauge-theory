import XuGap.TupleSplit

/-!
# A term-by-term matching of occupied and paired factors
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n]

def tupleRows (f : Fin k → Slot n → ℂ) : Matrix (Fin k) (FullSlot n) ℂ :=
  fun j i => f j (tupleSlot n i)

theorem tuple_linearWord (h : fitsDegree n k) (π : Perm (Paired (MajoranaPairs n)))
    (f : Fin k → Slot n → ℂ) :
    linearWord (((tupleRows f).submatrix (consecutiveRows h) id).submatrix id (physicalOrder n))
      (fun a => π (groupedSlots (tuplePairSplit h) (Sum.inl a))) =
    ∏ j : Fin k, f j ((slotOrder n).symm (tuplePerm n π (tupleAt n j.val))) := by
  unfold linearWord
  apply Fintype.prod_equiv (consecutiveRows h)
  rintro ⟨a,i⟩
  rw [tupleAt_row,tuplePerm_apply]
  rfl

theorem tuple_pairingWord (h : fitsDegree n k) (π : Perm (Paired (MajoranaPairs n)))
    (A : CBlock (FullSlot n)) :
    pairingWord (A.submatrix (physicalOrder n) (physicalOrder n))
      (fun b => π (groupedSlots (tuplePairSplit h) (Sum.inr b))) =
    ∏ j : Fin ((slotCount n-k)/2), orderedMatrix (tupleOp n A)
      (tuplePerm n π (tupleAt n (k+2*j.val))) (tuplePerm n π (tupleAt n (k+2*j.val+1))) := by
  unfold pairingWord
  apply Finset.prod_congr rfl
  intro j _
  have hz := tupleAt_pair h j 0
  rw [Fin.val_zero,add_zero] at hz
  have ho := tupleAt_pair h j 1
  rw [Fin.val_one] at ho
  rw [hz,ho,orderedMatrix,tuplePerm_apply,tuplePerm_apply,tupleOp_apply]
  rfl

theorem tuple_orderedWord (A : CBlock (FullSlot n)) (f : Fin k → Slot n → ℂ) :
    orderedWord (slotCount n) k (orderedMatrix (tupleOp n A))
      (fun j i => f j ((slotOrder n).symm i)) = rowCoefficient A (tupleRows f) := by
  rw [orderedWord,dif_neg (slotCount_pos n).ne']
  by_cases h : fitsDegree n k
  · rw [if_pos ((fits_slotCount n k).mpr h),rowCoefficient_split h,
      orderedInsertion,groupedTop,sourceTop,berezinTop,pairFactor,Fintype.card_fin]
    symm
    refine congrArg (fun z : ℂ => z / _) ?_
    letI : Fintype (Paired (MajoranaPairs n)) := inferInstance
    letI : DecidableEq (Paired (MajoranaPairs n)) := inferInstance
    apply Fintype.sum_equiv (tuplePerm n)
    intro π
    rw [sourceWord,tuple_linearWord,tuple_pairingWord,permutationWeight,tuplePerm_sign,mul_assoc]
    rfl
  · rw [if_neg (mt (fits_slotCount n k).mp h),rowCoefficient_missing _ _ h]

end XuGap

#print axioms XuGap.tuple_linearWord
#print axioms XuGap.tuple_pairingWord
#print axioms XuGap.tuple_orderedWord
