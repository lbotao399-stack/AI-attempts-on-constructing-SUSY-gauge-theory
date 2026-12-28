import XuGap.TupleSlot
import XuGap.SourceDegree

/-!
# Physical order, including the orientation of every open source word

Two different maps occur in a term of the alternating sum. The input
enumeration follows site, spin and colour in lexicographic order. The
output also changes the colour basis. The latter has positive sign.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

def physicalLex (n : ℕ) [NeZero n] : Paired (MajoranaPairs n) ≃ Fin (slotCount n) :=
  ((physicalOrder n).trans (rawTupleSlot n)).trans (slotOrder n)

def pairLex (n : ℕ) [NeZero n] : MajoranaPairs n ≃ Fin (6*n^4) :=
  let x := (tupleSite n).symm.trans (siteOrder n)
  let y := (prodCongr x (Equiv.refl (Fin 2))).trans finProdFinEquiv
  ((prodCongr y (Equiv.refl (Fin 3))).trans finProdFinEquiv).trans (finCongr (by ring))

def colorLex (n : ℕ) [NeZero n] : Perm (Fin (slotCount n)) :=
  ((rawTupleSlot n).trans (slotOrder n)).permCongr (reverseColor n)

def tuplePerm (n : ℕ) [NeZero n] :
    Perm (Paired (MajoranaPairs n)) ≃ Perm (Fin (slotCount n)) :=
  (physicalLex n).permCongr.trans (Equiv.mulLeft (colorLex n))

variable {n : ℕ} [NeZero n]

theorem physicalLex_rank (p : MajoranaPairs n) (i : Fin 2) :
    (physicalLex n (p,i)).val = i.val + 2 * (pairLex n p).val := by
  rcases p with ⟨⟨x,h⟩,c⟩
  have hr := physicalOrder_rank x h c i
  change (splitSpinColour c i).2.val + 3 * (splitSpinColour c i).1.val =
    i.val + 2 * c.val at hr
  let t := (siteOrder n ((tupleSite n).symm x)).val
  change (splitSpinColour c i).2.val + 3 * ((splitSpinColour c i).1.val + 2*h.val) +
    12*t = i.val + 2 * (c.val + 3 * (h.val + 2*t))
  omega

theorem tuplePerm_sign (π : Perm (Paired (MajoranaPairs n))) :
    Perm.sign (tuplePerm n π) = Perm.sign π := by
  change Perm.sign (colorLex n * (physicalLex n).permCongr π) = _
  rw [map_mul,colorLex,Perm.sign_permCongr,reverseColor_sign,one_mul,Perm.sign_permCongr]

theorem tuplePerm_apply (π : Perm (Paired (MajoranaPairs n))) (p : Paired (MajoranaPairs n)) :
    (slotOrder n).symm (tuplePerm n π (physicalLex n p)) =
      tupleSlot n (physicalOrder n (π p)) := by
  change (slotOrder n).symm (colorLex n
    ((physicalLex n).permCongr π (physicalLex n p))) = _
  rw [permCongr_apply,Equiv.symm_apply_apply,colorLex,permCongr_apply]
  change (slotOrder n).symm (slotOrder n (rawTupleSlot n (reverseColor n
    (((rawTupleSlot n).trans (slotOrder n)).symm
      (((rawTupleSlot n).trans (slotOrder n)) (physicalOrder n (π p))))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

end XuGap

#print axioms XuGap.physicalLex_rank
#print axioms XuGap.tuplePerm_sign
#print axioms XuGap.tuplePerm_apply
