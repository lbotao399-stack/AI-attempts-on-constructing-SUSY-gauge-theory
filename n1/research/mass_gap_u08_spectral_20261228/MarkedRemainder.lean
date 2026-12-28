import XuGap.HeightDeletion
import XuGap.WordResponse

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Absolute price of a marked pair beside an undivided word

The cap is paid on the first response. The inverse-height cost only
multiplies replacements in the spectator word. There is no power of
the dimension or reciprocal of the uncut source coefficient.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β H K : ℝ} {S : Finset ℝ} {w : ℝ → ℂ}

def replacementSum (U : Config n) (y : Test (Slot n)) (l : List (Test (Slot n))) : ℝ :=
  ∑ i : Fin l.length, rowLength (l.get i) * ‖sourceWordAt U (y :: l.eraseIdx i.val)‖

def markedResponse (U : Config n) (y : Test (Slot n)) (l : List (Test (Slot n))) : ℝ :=
  rowLength (response (centeredSource U) (y :: l))

theorem replacement_sum_nn (U : Config n) (y : Test (Slot n)) (l : List (Test (Slot n))) :
    0 ≤ replacementSum U y l :=
  sum_nonneg fun _ _ => mul_nonneg (rowLength_nn _) (norm_nonneg _)

theorem marked_response_nn (U : Config n) (y : Test (Slot n)) (l : List (Test (Slot n))) :
    0 ≤ markedResponse U y l := rowLength_nn _

theorem replacement_price (ha : gaugeDensity β U ≠ 0) (m : CutProfile S w H K)
    (x y : Test (Slot n)) (l : List (Test (Slot n))) :
    ∑ s ∈ S, ∑ i : Fin l.length,
      ‖w s * lineAt U s x (l.get i)‖ * ‖sourceWordAt U (y :: l.eraseIdx i.val)‖ ≤
        K * rowLength x * replacementSum U y l := by
  rw [sum_comm,replacementSum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul,← mul_assoc,mul_assoc K]
  exact mul_le_mul_of_nonneg_right (profile_line ha m x _) (norm_nonneg _)

theorem marked_price (ha : gaugeDensity β U ≠ 0) (m : CutProfile S w H K)
    (x y : Test (Slot n)) (l : List (Test (Slot n))) :
    (∑ s ∈ S, ‖w s * lineAt U s x y‖) * ‖sourceWordAt U l‖ ≤
      rowLength x * (H * markedResponse U y l + K * replacementSum U y l) := by
  rw [Finset.sum_mul]
  refine (sum_le_sum fun s h => height_inequality ha (m.positive s h) (w s) x y l).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (measured_cap ha m.bound m.cap (centeredSource U) x (y :: l))
    (replacement_price ha m x y l)).trans_eq ?_
  unfold markedResponse
  ring

#print axioms XuGap.OriginalMeasure.Occupied.replacement_sum_nn
#print axioms XuGap.OriginalMeasure.Occupied.marked_response_nn
#print axioms XuGap.OriginalMeasure.Occupied.replacement_price
#print axioms XuGap.OriginalMeasure.Occupied.marked_price

end XuGap.OriginalMeasure.Occupied
