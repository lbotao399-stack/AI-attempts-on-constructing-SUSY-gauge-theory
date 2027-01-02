import ExactContacts.FourModes
import XuGap.AuxiliaryWords

/-!
# The independent auxiliary Gaussian gives the two marked doublets

The physical mass rows have the spin order 0,1 at each point.
Visiting them reverses the order of the centered actions. The two
transpositions in the two doublets cancel.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace ExactContacts.Marked
variable {n : ℕ}

def massList (p q : Point n) :=
  [unitRow (first p),unitRow (second p),unitRow (first q),unitRow (second q)]

theorem interchange (i j : Slot n) (w : Bra (Slot n)) :
    step i (step j w) = -step j (step i w) :=
  centered_anti charge_transpose _ _ _

theorem double_visit (p q : Point n) :
    visit charge (massList p q) 1 = stack (quartet p q) := by
  change step (second q) (step (first q) (step (second p) (step (first p) 1))) =
    step (first q) (step (second q) (step (first p) (step (second p) 1)))
  rw [interchange (second p),map_neg,map_neg,interchange (second q),neg_neg]

variable [NeZero n] (e : Even n) (W : Ket (Slot n)) {p q : Point n}

include e in
theorem joint_marks (d : p ≠ q) :
    jointRead 0 (massList p q) W (gaussian (-charge)) = W (mark p * mark q) := by
  rw [center_aux e,double_visit,pair_stack d]

include e in
theorem joint_diagonal (p : Point n) :
    jointRead 0 (massList p p) W (gaussian (-charge)) = 0 := by
  rw [center_aux e,double_visit]
  change W (step (first p) (step (second p) (step (first p) (step (second p) 1)))) = _
  rw [interchange (second p) (first p),map_neg,step,centered_repeat charge_transpose,
    neg_zero,map_zero]

end ExactContacts.Marked
