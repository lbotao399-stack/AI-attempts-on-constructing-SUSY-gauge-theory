import XuGap.RetainedEstimate
import XuGap.RetainedTransfer

/-!
# Either one of the two single-slot occupations

Use equality of the two single contributions before forming the
positive mixture. Keeping the two partner choices summed here
would cost an unnecessary factor two.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {m β : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (p l a : List (Line n)) (x : Line n)
include e ha hm

theorem single_estimate :
    √(fullSquares (original U) l
      (insertions (m:ℂ) p (centered charge x.row (pairedBra a)))) ≤
      √(complete U m p l a * complete U m p l (x::a)) := by
  induction p generalizing a with
  | nil =>
    rw [none,fixed_single e ha,complete_base _ _ _ e ha,complete_base _ _ _ e ha]
  | cons y ys ih =>
    have hxy : complete U m ys l (y::x::a) = complete U m ys l (x::y::a) :=
      (complete_push U m ys l a y [x]).symm
    rw [step,← insertions_put,y.comm_field,← pairedBra_cons,
      complete_micro,complete_micro,hxy]
    apply (mixed_step (original U) l [] _ _ hm).trans
    apply (add_le_add (ih a) (mul_le_mul_of_nonneg_left (ih (y::a)) hm)).trans
    exact root_mix (complete_nonneg _ _ _ e ha hm) (complete_nonneg _ _ _ e ha hm)
      (complete_nonneg _ _ _ e ha hm) (complete_nonneg _ _ _ e ha hm) hm

theorem single_square :
    fullSquares (original U) l
      (insertions (m:ℂ) p (centered charge x.row (pairedBra a))) ≤
      complete U m p l a * complete U m p l (x::a) := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (single_estimate e ha hm p l a x) 2
  rwa [Real.sq_sqrt (full_nonneg _ _ _),Real.sq_sqrt
    (mul_nonneg (complete_nonneg _ _ _ e ha hm) (complete_nonneg _ _ _ e ha hm))] at h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.single_estimate
#print axioms XuGap.OriginalMeasure.Occupied.Mass.single_square

end XuGap.OriginalMeasure.Occupied.Mass
