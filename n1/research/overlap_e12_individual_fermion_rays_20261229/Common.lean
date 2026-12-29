import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
Divergence does not determine an individual response on a common
transport. The marked response retains exactly the conjugated
generator up to its own sign, including an inverse traversal.
-/

variable {A : Type*} [Ring A]

theorem same_terminal {L R Li Ri : A} (hL : L * Li = 1) (hR : R * Ri = 1) :
    (L * R) * (Ri * Li) = 1 := by
  rw [← mul_assoc, mul_assoc L R, hR, mul_one, hL]

theorem first_mark {L R Li Ri X : A} (hR : R * Ri = 1) :
    (L * X * R) * (Ri * Li) = L * X * Li := by
  rw [← mul_assoc, mul_assoc (L * X), hR, mul_one]

theorem second_mark {L R Li Ri X : A} (hR : R * Ri = 1) :
    (L * R) * (Ri * (-X) * Li) = -(L * X * Li) := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc L R, hR, mul_one, mul_neg, neg_mul]

theorem skew_sum {L R Li Ri X : A} (hR : R * Ri = 1) :
    (L * X * R) * (Ri * Li) + (L * R) * (Ri * (-X) * Li) = 0 := by
  rw [first_mark hR, second_mark hR, add_neg_cancel]

theorem inverse_on_cut {U V X : A} (h : V * U = 1) :
    -(V * (X * U) * V) * U = -(V * X * U) := by
  simp only [neg_mul]
  rw [mul_assoc (V * _), h, mul_one, mul_assoc]

#print axioms Overlap.Rays.same_terminal
#print axioms Overlap.Rays.first_mark
#print axioms Overlap.Rays.second_mark
#print axioms Overlap.Rays.skew_sum
#print axioms Overlap.Rays.inverse_on_cut

end Overlap.Rays
