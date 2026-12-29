import XuGap.RetainedAssign
import XuGap.RetainedSquare
import XuGap.RetainedSlots

/-!
# Exact mixed norm in a fixed microscopic subset
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0)

theorem rotate_output (U : Config n) (l j a : List (Line n)) (x : Line n) :
    convPairs (optional U (x::l)) j a a =
      convPairs (optional U l) j a a + convPairs (optional U l) (j++[x]) a a +
      convPairs (optional U l) j (x::a) (x::a) := by
  have h : optional U (x::l) = fun b => optional U l b + optional U l (x::b) :=
    funext fun b => optional_step U l b x
  rw [h,split_optional j a x (optional_rules U l)]

include e ha

theorem mixed_square (l j a : List (Line n)) :
    mixed (original U) l j (pairedBra a) = convPairs (optional U l) j a a := by
  induction j using List.reverseRecOn generalizing a l with
  | nil =>
    rw [mixed_nil,fixed_square e ha,convPairs,assign_nil,List.nil_append,sq]
  | append_singleton j x ih =>
    have h := ih (x::l) a
    rw [separate,← pairedBra_cons,ih l a,ih l (x::a),rotate_output] at h
    exact add_left_cancel (add_right_cancel h)

#print axioms XuGap.OriginalMeasure.Occupied.Mass.rotate_output
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_square

end XuGap.OriginalMeasure.Occupied.Mass
