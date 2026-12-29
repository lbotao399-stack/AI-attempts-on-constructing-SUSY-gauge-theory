import XuGap.CompleteProduct
import XuGap.CompleteRemoval

/-!
# The exact contraction shift on the full microscopic set
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (t : ℂ) (z : Test (Slot n)) (a : Bra (Slot n))

theorem next_shift (l : List (Line n)) (w : Test (Slot n)) (i j : Slot n)
    (h : unitRow i ᵥ* charge = unitRow j)
    (ih : remove z (insertions t l a) = insertions t l (remove z a) -
      t • centered charge w (insertions t l a)) :
    remove z (insertions t (coordinate i :: l) a) =
      insertions t (coordinate i :: l) (remove z a) -
      t • centered charge (w + kick (unitRow i) (unitRow j) z)
        (insertions t (coordinate i :: l) a) := by
  rw [step,step,map_add,map_smul,remove_put i j h,ih,map_sub,map_smul,
    (coordinate i).comm_field,map_add (centered charge),LinearMap.add_apply,
    kick_put i j h,map_add,map_smul]
  module

variable [NeZero n]

theorem finite_shift (r : ℕ) (h : r+r ≤ slotCount n) :
    remove z (insertions t (frameList n r) a) = insertions t (frameList n r) (remove z a) -
      t • centered charge (sweep n (r+r) z) (insertions t (frameList n r) a) := by
  induction r with
  | zero =>
    rw [frameList,none,none,sweep_empty,map_zero,LinearMap.zero_apply,smul_zero,sub_zero]
  | succ r ih =>
    have he : Even (r+r) := ⟨r,rfl⟩
    have hr : r+r+2 ≤ slotCount n := by omega
    rw [frameList,show r.succ+r.succ = r+r+2 by omega,sweep_pair _ he hr]
    exact next_shift t z a _ _ _ _ (row_pair _ he hr) (ih (by omega))

theorem full_shift :
    remove z (insertions t (chargeBasis n) a) = insertions t (chargeBasis n) (remove z a) -
      t • centered charge (z ᵥ* charge) (insertions t (chargeBasis n) a) := by
  have e := slot_even n
  rw [Nat.even_iff] at e
  have h : slotCount n / 2 + slotCount n / 2 = slotCount n := by omega
  have g := finite_shift t z a _ h.le
  rw [h,sweep_full] at g
  exact g

#print axioms XuGap.OriginalMeasure.Occupied.Mass.next_shift
#print axioms XuGap.OriginalMeasure.Occupied.Mass.finite_shift
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_shift

end XuGap.OriginalMeasure.Occupied.Mass
