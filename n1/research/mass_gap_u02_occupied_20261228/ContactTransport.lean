import XuGap.ContactProduct

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The contact and auxiliary products implement opposite shifts
-/

variable {n : ℕ} [NeZero n]

theorem direct_shear (r : ℕ) (h : r + r ≤ slotCount n) :
    Shear (direct n r) (sweep n (r+r)) := by
  induction r with
  | zero =>
    rw [show sweep n (0+0) = (fun _ => 0) from funext sweep_empty]
    exact trivial_shear (I := Slot n)
  | succ r ih =>
    rw [direct,show r.succ + r.succ = r+r+2 by omega]
    have d := (ih (by omega)).prod
      (pair_shear 1 (unitRow (labelAt n (r+r))) (unitRow (labelAt n (r+r+1))))
    have e : sweep n (r+r+2) = (fun f =>
        sweep n (r+r) f + (1:ℂ) • kick (unitRow (labelAt n (r+r)))
          (unitRow (labelAt n (r+r+1))) f) := by
      funext f
      rw [sweep_pair _ ⟨r,rfl⟩ (by omega),one_smul]
    rw [e]
    exact d

theorem inverse_shear (r : ℕ) (h : r+r ≤ slotCount n) :
    Shear (inverse n r) (fun f => -sweep n (r+r) f) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add,sweep_empty,neg_zero,inverse]
    exact trivial_shear (I := Slot n)
  | succ r ih =>
    rw [inverse,show r.succ + r.succ = r+r+2 by omega]
    have d := (pair_shear (-1) (unitRow (labelAt n (r+r))) (unitRow (labelAt n (r+r+1)))).prod
      (ih (by omega))
    simp only [neg_one_smul,← neg_add,add_comm (kick _ _ _)] at d
    simp only [sweep_pair (r+r) ⟨r,rfl⟩ (show r+r+2 ≤ slotCount n by omega)]
    exact d

theorem contact_shear : Shear (contact n) (fun f => f ᵥ* charge) := by
  have e := slot_even n
  rw [Nat.even_iff] at e
  have d : slotCount n / 2 + slotCount n / 2 = slotCount n := by omega
  have t := direct_shear _ d.le
  rw [d,show sweep n (slotCount n) = (fun f => f ᵥ* charge) from funext sweep_full] at t
  exact t

theorem auxiliary_shear : Shear (auxiliary n) (fun f => -(f ᵥ* charge)) := by
  have e := slot_even n
  rw [Nat.even_iff] at e
  have d : slotCount n / 2 + slotCount n / 2 = slotCount n := by omega
  have t := inverse_shear _ d.le
  simp only [d,sweep_full] at t
  exact t

#print axioms XuGap.OriginalMeasure.Occupied.direct_shear
#print axioms XuGap.OriginalMeasure.Occupied.inverse_shear
#print axioms XuGap.OriginalMeasure.Occupied.contact_shear
#print axioms XuGap.OriginalMeasure.Occupied.auxiliary_shear

end XuGap.OriginalMeasure.Occupied
