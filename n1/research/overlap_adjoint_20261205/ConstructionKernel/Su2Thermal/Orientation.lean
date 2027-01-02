import Su2Thermal.Spectral

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/ChargePairs.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure

theorem skew_lifted_charge (n : Shape) :
    Skew (orderedMatrix (charge (n := n))) := by
  intro i j
  unfold orderedMatrix charge liftSpin
  rw [skew_charge]
  split
  · next h =>
      rw [if_pos ⟨h.1.symm,h.2.symm⟩]
  · next h =>
      rw [if_neg (fun e => h ⟨e.1.symm,e.2.symm⟩),neg_zero]

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/SitePacking.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Equiv
variable {n : Shape}

def splitSite (n : Shape) : Fin (slotCount n) ≃ Site n × Fin 12 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (siteOrder n).symm (Equiv.refl _))

def packed (n : Shape) : SlotPerm (slotCount n) :=
  ((splitSite n).trans (prodCongrRight (fun _ => chargePairs))).trans (splitSite n).symm

theorem packed_sign (e : Even n.space) : orientation (packed n) = 1 := by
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
    (Fin.divNat (m := n.space*(n.space*(n.space*n.time))) (n := 12) j))).val = _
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

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/ChargeOrientation.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
variable {n : Shape}

theorem slot_even (n : Shape) : Even (slotCount n) := by
  rw [slotCount_eq]
  exact Even.mul_right (by decide : Even 12) _

theorem slot_nonzero (n : Shape) : NeZero (slotCount n) := by
  rw [slotCount_eq]
  exact ⟨mul_ne_zero (by decide) (mul_ne_zero (pow_ne_zero _ (NeZero.ne n.space)) (NeZero.ne n.time))⟩

attribute [local instance] slot_nonzero

theorem paired_charge (n : Shape) :
    PairedFrame (orderedMatrix (charge (n := n))) (packed n) := by
  intro k e t
  obtain ⟨h₁,h₂,h₃⟩ := packed_neighbors (n := n) k e t
  funext j
  unfold orderedMatrix basisRow
  simp only [← (slotOrder n).symm.injective.eq_iff,packed_slot]
  unfold charge liftSpin
  dsimp only
  simp only [h₁,Prod.ext_iff (α := Site n)]
  by_cases h : (splitSite n (posAt _ (k+1))).1 = ((slotOrder n).symm j).1
  · simp only [h,true_and]
    exact local_pair _ _ h₂ h₃ ((slotOrder n).symm j).2
  · simp only [h,false_and,if_false]

theorem charge_orientation (e : Even n.space) :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge (n := n))) = 1 := by
  rw [paired_eval _ (packed n) (skew_lifted_charge n) (paired_charge n) (slot_even n),
    packed_sign e]

theorem unit_mass_matrix (U : Config n) : majoranaMatrix U 1 = charge := by
  simp [majoranaMatrix,massive]

theorem unit_mass_vacuum (e : Even n.space) (U : Config n) : vacuum U 1 = 1 := by
  unfold vacuum
  rw [unit_mass_matrix,charge_orientation e]

end Thermal.OriginalMeasure
end
end
