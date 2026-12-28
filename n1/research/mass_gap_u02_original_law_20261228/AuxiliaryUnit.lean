import XuGap.AuxiliaryBasis

/-!
# The physical auxiliary Gaussian has unit normalization

The complement matrix is minus charge, in the actual original
slot order. Its Pfaffian is one on every allowed even torus.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {N m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem slotWord_empty (o : I ≃ Fin N) (hn : 0 < N) (h : m*2 = N) (A : CBlock I) :
    slotWord o A (0 : Matrix (Fin 0) I ℂ) =
    orderedPf (A.submatrix (pairedTail o h) (pairedTail o h)) := by
  have hs : 0+m*2 = N := by omega
  rw [slotWord_top o hn A _ hs,
    show (0 : Matrix (Fin 0) I ℂ) = selectedRows ((wordSlots hs).trans o.symm) by
      ext i; exact Fin.elim0 i,selectedRows_minor]
  have he (p : Paired (Fin m)) : ((wordSlots hs).trans o.symm) (Sum.inr p) = pairedTail o h p := by
    rw [Equiv.trans_apply,pairedTail,Equiv.trans_apply]
    apply congrArg o.symm
    apply Fin.ext
    change 0 + (finProdFinEquiv p).val = (finProdFinEquiv p).val
    omega
  simp only [remainingBlock,he]

theorem evenPairs_pf_neg {P : Type*} [Fintype P] [DecidableEq P]
    (hp : Even (Fintype.card P)) (A : CBlock (Paired P)) : orderedPf (-A) = orderedPf A := by
  have he : pairingWord (P := P) (-A) = pairingWord A := by
    funext g
    simp only [pairingWord,neg_apply,Finset.prod_neg,Finset.card_univ,Even.neg_one_pow hp,one_mul]
  rw [orderedPf,he,orderedPf]

theorem originalSlots_halves (n : ℕ) : (6*n^4)*2 = slotCount n := by
  rw [slotCount_eq]
  ring

theorem original_charge_word (r : ActualU1FiniteRegulator) :
    slotWord (slotOrder r.geometry.n) charge (0 : Matrix (Fin 0) r.slots ℂ) = 1 := by
  let n := r.geometry.n
  let V := tupleConfig n 1
  have he : ActualFiniteSU2OverlapU01.majoranaMatrix V 1 = charge := by
    simp [ActualFiniteSU2OverlapU01.majoranaMatrix,massive]
  have hf : fieldWord V 1 0 (0 : Matrix (Fin 0) r.slots ℂ) = vacuum V 1 := by
    rw [← fieldWord_empty]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [← he,← fieldWord_slot,hf,tupleConfig_vacuum _ (gaugeDensity_one_pos r.beta).ne',
    majoranaPf_one r.geometry.even]

theorem original_auxiliary_unit (r : ActualU1FiniteRegulator) :
    let o := pairedTail (slotOrder r.geometry.n) (originalSlots_halves r.geometry.n)
    orderedPf ((-charge).submatrix o o) = 1 := by
  dsimp only
  change orderedPf (-(charge.submatrix (pairedTail (slotOrder r.geometry.n)
    (originalSlots_halves _)) (pairedTail (slotOrder r.geometry.n) (originalSlots_halves _)))) = 1
  rw [evenPairs_pf_neg,← slotWord_empty (slotOrder r.geometry.n) (slotCount_pos _),original_charge_word r]
  rw [Fintype.card_fin]
  exact ⟨3*r.geometry.n^4,by ring⟩

end XuGap

#print axioms XuGap.slotWord_empty
#print axioms XuGap.evenPairs_pf_neg
#print axioms XuGap.originalSlots_halves
#print axioms XuGap.original_charge_word
#print axioms XuGap.original_auxiliary_unit
