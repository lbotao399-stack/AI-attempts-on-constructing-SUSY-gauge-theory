import XuGap.OriginalLines

/-!
# Parseval identity for the literal physical labels
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem physicalLabel_gram (x : OriginalLine n) :
    (physicalLabel x).gram = ∑ a : Fin 2, rowGram (lineBasis x a) := by
  rw [Fin.sum_univ_two,← physicalLabel_mate]
  rfl

theorem single_gram_sum {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ i : I, rowGram (Pi.single i 1)) = (1 : CBlock I) := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · simp [rowGram,vecMulVec_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  · intro k _ hk
    simp [rowGram,vecMulVec_apply,Pi.single_apply,hk.symm]
  simp

def originalPairFrame (n : ℕ) : List (PairLabel n) :=
  (Finset.univ : Finset (OriginalLine n)).toList.map physicalLabel

theorem originalPairFrame_gram (n : ℕ) [NeZero n] :
    ((originalPairFrame n).map PairLabel.gram).sum = 1 := by
  rw [originalPairFrame,List.map_map,Finset.sum_map_toList]
  simp only [Function.comp_apply,physicalLabel_gram]
  rw [← Fintype.sum_prod_type',← single_gram_sum]
  exact Fintype.sum_equiv (originalLineSlot n) _ _ fun _ => rfl

end XuGap

#print axioms XuGap.physicalLabel_gram
#print axioms XuGap.single_gram_sum
#print axioms XuGap.originalPairFrame_gram
