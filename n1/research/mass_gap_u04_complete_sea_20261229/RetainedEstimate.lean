import XuGap.RetainedIdentity
import XuGap.RetainedPositive
import XuGap.RetainedSplit
import XuGap.RetainedTriangle

/-!
# Mixture over arbitrary microscopic subsets with the physical coefficient m

No symmetry or independence of the prescribed single inputs is needed.
Each subset contributes to both positive factors in the bound.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)
    (p l j a : List (Line n))

theorem complete_push (x : Line n) (b : List (Line n)) :
    complete U m p l (b ++ x::a) = complete U m p l (x::(b++a)) := by
  rw [complete,complete,pairedBra_perm (List.perm_middle (a := x) (l₁ := b) (l₂ := a))]

theorem complete_step (x : Line n) :
    (fun b => complete U m (x::p) l (b++a)) =
      fun b => complete U m p l (b++a) + m * complete U m p l (b ++ x::a) := by
  funext b
  rw [complete_micro,complete_push]

variable {U m} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
include e ha hm

theorem mixed_estimate :
    √(mixed (original U) l j (insertions (m:ℂ) p (pairedBra a))) ≤
      splitSum j (fun b => complete U m p l (b++a)) := by
  induction p generalizing a with
  | nil =>
    simp only [none,mixed_square e ha,convPairs,complete_base _ _ _ e ha]
    exact split_bound j (fun b => optional U l (b++a)) (fun _ => optional_nonneg _ _ e ha)
  | cons x xs ih =>
    rw [step,← insertions_put,← pairedBra_cons,complete_step]
    apply (mixed_step _ _ _ _ _ hm).trans
    apply (add_le_add (ih a) (mul_le_mul_of_nonneg_left (ih (x::a)) hm)).trans
    exact split_mix j _ _ hm (fun _ => complete_nonneg _ _ _ e ha hm)
      (fun _ => complete_nonneg _ _ _ e ha hm)

theorem full_estimate :
    √(fullSquares (original U) l (insertions (m:ℂ) p (pairedBra a))) ≤
      complete U m p l a := by
  have h := mixed_estimate p l [] a e ha hm
  rwa [mixed_nil,splitSum,assign_nil,List.nil_append,
    Real.sqrt_mul_self (complete_nonneg _ _ _ e ha hm)] at h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_push
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_step
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_estimate
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_estimate

end XuGap.OriginalMeasure.Occupied.Mass
