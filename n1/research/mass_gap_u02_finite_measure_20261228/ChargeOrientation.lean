import XuGap.SitePacking

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The vacuum polynomial at unit mass in the original field ordering
-/

variable {n : ℕ}

theorem slot_even (n : ℕ) : Even (slotCount n) := by
  rw [slotCount_eq]
  exact Even.mul_right (by decide : Even 12) _

theorem slot_nonzero (n : ℕ) [NeZero n] : NeZero (slotCount n) := by
  rw [slotCount_eq]
  exact ⟨mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne n))⟩

attribute [local instance] slot_nonzero

theorem paired_charge (n : ℕ) [NeZero n] :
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

theorem charge_orientation (e : Even n) [NeZero n] :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge (n := n))) = 1 := by
  rw [paired_eval _ (packed n) (skew_lifted_charge n) (paired_charge n) (slot_even n),
    packed_sign e]

theorem unit_mass_matrix [NeZero n] (U : Config n) : majoranaMatrix U 1 = charge := by
  simp [majoranaMatrix,massive]

theorem unit_mass_vacuum (e : Even n) [NeZero n] (U : Config n) : vacuum U 1 = 1 := by
  unfold vacuum
  rw [unit_mass_matrix,charge_orientation e]

#print axioms XuGap.OriginalMeasure.slot_even
#print axioms XuGap.OriginalMeasure.slot_nonzero
#print axioms XuGap.OriginalMeasure.paired_charge
#print axioms XuGap.OriginalMeasure.charge_orientation
#print axioms XuGap.OriginalMeasure.unit_mass_matrix
#print axioms XuGap.OriginalMeasure.unit_mass_vacuum

end XuGap.OriginalMeasure
