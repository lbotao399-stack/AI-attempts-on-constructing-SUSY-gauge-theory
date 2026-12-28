import XuGap.ChargePairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Restoring the physical lexicographic order after pairing
-/

open Equiv
variable {n : ℕ}

def splitSite (n : ℕ) : Fin (slotCount n) ≃ Site n × Fin 12 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (siteOrder n).symm (Equiv.refl _))

def packed (n : ℕ) : SlotPerm (slotCount n) :=
  ((splitSite n).trans (prodCongrRight (fun _ => chargePairs))).trans (splitSite n).symm

theorem packed_sign (e : Even n) : orientation (packed n) = 1 := by
  have c : Even (Fintype.card (Site n)) := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    exact e.mul_right _
  obtain ⟨k,hk⟩ := c
  unfold orientation packed
  rw [Perm.sign_trans_trans_symm,Perm.sign_prodCongrRight,prod_const,
    card_univ,hk,← two_mul,pow_mul,Int.units_sq,one_pow]
  simp

theorem packed_slot (j : Fin (slotCount n)) :
    (slotOrder n).symm (packed n j) =
      ((splitSite n j).1,localSlot (splitSite n j).2) := by
  change (slotOrder n).symm ((splitSite n).symm
    ((splitSite n j).1,chargePairs (splitSite n j).2)) = _
  simp [slotOrder,splitSite,localSlot]

theorem split_site_val (j : Fin (slotCount n)) :
    (siteOrder n (splitSite n j).1).val = j.val / 12 := by
  change (siteOrder n ((siteOrder n).symm
    (Fin.divNat (m := n*(n*(n*n))) (n := 12) j))).val = _
  rw [apply_symm_apply]
  rfl

theorem split_color_val (j : Fin (slotCount n)) :
    (splitSite n j).2.val = j.val % 12 := rfl

theorem packed_neighbors [NeZero (slotCount n)] (k : ℕ) (e : Even k) (t : k + 2 ≤ slotCount n) :
    let a := splitSite n (posAt _ k)
    let b := splitSite n (posAt _ (k+1))
    a.1 = b.1 ∧ Even a.2.val ∧ b.2.val = a.2.val+1 := by
  dsimp only
  obtain ⟨m,hm⟩ := e
  have g : k < slotCount n := by omega
  have f : k+1 < slotCount n := by omega
  constructor
  · apply (siteOrder n).injective
    apply Fin.ext
    rw [split_site_val,split_site_val,posAt_val g,posAt_val f]
    omega
  rw [split_color_val,split_color_val,posAt_val g,posAt_val f]
  exact ⟨⟨(k%12)/2,by omega⟩,by omega⟩

#print axioms XuGap.OriginalMeasure.packed_sign
#print axioms XuGap.OriginalMeasure.packed_slot
#print axioms XuGap.OriginalMeasure.split_site_val
#print axioms XuGap.OriginalMeasure.split_color_val
#print axioms XuGap.OriginalMeasure.packed_neighbors

end XuGap.OriginalMeasure
