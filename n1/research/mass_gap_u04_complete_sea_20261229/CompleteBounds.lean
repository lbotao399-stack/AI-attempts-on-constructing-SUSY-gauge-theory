import XuGap.CompletePhysical
import XuGap.RetainedPositive

/-!
# Two-sided comparison of complete readings

These pointwise constants depend on the number of microscopic
lines. They are not asserted uniform as the spacing decreases.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {β s m : ℝ}
    (p l a : List (Line n)) (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hs : 0 ≤ s) (hm : s ≤ m)
include e ha hs hm

theorem complete_mono : complete U s p l a ≤ complete U m p l a := by
  induction p generalizing a with
  | nil => rw [complete_base s _ _ e ha, complete_base m _ _ e ha]
  | cons x xs ih =>
    rw [complete_micro,complete_micro]
    exact add_le_add (ih a)
      (mul_le_mul hm (ih (x::a)) (complete_nonneg _ _ _ e ha hs) (hs.trans hm))

theorem scale_cost :
    s ^ p.length * complete U m p l a ≤ m ^ p.length * complete U s p l a := by
  induction p generalizing a with
  | nil => rw [complete_base s _ _ e ha,complete_base m _ _ e ha,List.length_nil,pow_zero,pow_zero]
  | cons x xs ih =>
    have hn := hs.trans hm
    have h₀ := mul_le_mul hm (ih a)
      (mul_nonneg (pow_nonneg hs _) (complete_nonneg _ _ _ e ha hn)) hn
    have h₁ := mul_le_mul_of_nonneg_left (ih (x::a)) (mul_nonneg hs hn)
    rw [List.length_cons,pow_succ,pow_succ,complete_micro,complete_micro]
    convert add_le_add h₀ h₁ using 1 <;> ring

theorem scale_moment :
    s ^ p.length * moment U m p a ≤ m ^ p.length * moment U s p a := by
  have h := scale_cost p [] a e ha hs hm
  rw [complete_no_output _ _ _ e ha,complete_no_output _ _ _ e ha] at h
  exact h

omit hs hm in
theorem vacuum_sandwich (h : 0 ≤ m) (h' : m ≤ 1) :
    m ^ (chargeBasis n).length ≤ (vacuum U m).re ∧ (vacuum U m).re ≤ 1 := by
  refine ⟨?_,vacuum_at_most_one e ha h h'⟩
  have b := scale_moment (chargeBasis n) [] e ha h h'
  rw [moment_one e ha,one_pow,one_mul,mul_one] at b
  rw [vacuum_polynomial e ha h h',Complex.ofReal_re]
  exact b

#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_mono
#print axioms XuGap.OriginalMeasure.Occupied.Mass.scale_cost
#print axioms XuGap.OriginalMeasure.Occupied.Mass.scale_moment
#print axioms XuGap.OriginalMeasure.Occupied.Mass.vacuum_sandwich

end XuGap.OriginalMeasure.Occupied.Mass
