import XuGap.RetainedMoment
import XuGap.CompleteEquation

/-!
# Positive complete-line readings under a mass insertion

The input list p is summed with mass m, the output list l is
summed with unit strength, and a is compulsory throughout.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)
    (p l a : List (Line n)) (x : Line n)

def complete := (original U (insertions 1 l (insertions (m:ℂ) p (pairedBra a)))).re

theorem complete_micro :
    complete U m (x::p) l a = complete U m p l a + m * complete U m p l (x::a) := by
  simp only [complete,step,pairedBra_cons,insertions_put,map_add,map_smul,smul_eq_mul,
    Complex.add_re,Complex.re_ofReal_mul]

theorem complete_out :
    complete U m p (x::l) a = complete U m p l a + complete U m p l (x::a) := by
  simp only [complete,step,one_smul,pairedBra_cons,insertions_put,map_add,Complex.add_re]

omit [NeZero n] in
theorem commute_lists (s t : ℂ) (v : Bra (Slot n)) :
    insertions s p (insertions t l v) = insertions t l (insertions s p v) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [step t,step t,map_add,map_smul,insertions_put,ih]

variable {U} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem complete_base : complete U m [] l a = optional U l a := by
  rw [complete,none,← optional_cast _ _ e ha,Complex.ofReal_re]

theorem complete_no_output : complete U m p [] a = moment U m p a := by
  rw [complete,none,← expansion _ _ _ e ha,Complex.ofReal_re]

theorem complete_cast : (complete U m p l a : ℂ) =
    original U (insertions 1 l (insertions (m:ℂ) p (pairedBra a))) := by
  induction p generalizing a with
  | nil =>
    rw [complete_base _ _ _ e ha,none,optional_cast _ _ e ha]
  | cons y ys ih =>
    rw [complete_micro,Complex.ofReal_add,Complex.ofReal_mul,ih,ih,pairedBra_cons,
      insertions_put (m:ℂ),step (m:ℂ),map_add,map_smul,map_add,map_smul,smul_eq_mul]

theorem complete_linear :
    (complete U m (chargeBasis n) l a : ℂ) = inserted U m (insertions 1 l (pairedBra a)) := by
  rw [complete_cast _ _ _ _ e ha,inserted,LinearMap.comp_apply,commute_lists]

variable {m} (hm : 0 ≤ m)
include hm

theorem complete_nonneg : 0 ≤ complete U m p l a := by
  induction p generalizing a with
  | nil =>
    rw [complete_base _ _ _ e ha]
    exact optional_nonneg _ _ e ha
  | cons y ys ih =>
    rw [complete_micro]
    exact add_nonneg (ih a) (mul_nonneg hm (ih (y::a)))

theorem compulsory_le : moment U m p a ≤ complete U m p l a := by
  induction l with
  | nil => exact (complete_no_output _ _ _ e ha).symm.le
  | cons y ys ih =>
    rw [complete_out]
    exact ih.trans (le_add_of_nonneg_right (complete_nonneg _ _ _ e ha hm))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_micro
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_out
#print axioms XuGap.OriginalMeasure.Occupied.Mass.commute_lists
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_base
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_no_output
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_cast
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_linear
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.compulsory_le

end XuGap.OriginalMeasure.Occupied.Mass
