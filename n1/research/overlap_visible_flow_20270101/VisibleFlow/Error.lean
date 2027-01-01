import VisibleFlow.Pivot
import VisibleFlow.Opposite

/-! Tests stopped at each column's own weight can miss a nonzero commutator of the next pivot. The size of the discrepancy is two in one coordinate. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LevelFlow (mainBlock restBlock)
open scoped Classical
variable {P : Symbol} (h : AtOrigin P)

theorem own (n : ℕ) (p : 0 < n) (u : n ≤ 8) (v : DataAt n) :
    Pass (flat P h) (spinFlat n) (coupled n) n v := by
  rcases u.eq_or_lt with e | e
  · subst n
    exact congrArg (readings (flat P h).read true 8) (eight_turn h v)
  · exact (reflects_seven h n p (Nat.le_of_lt_succ e) v).list (Nat.le_of_lt_succ e)

theorem at_cross (v : DataAt 8) :
    mainBlock (flat P h) coupled 8 v q8 = v q8 - v p8 := by
  rw [block8,subtractRow,Pi.sub_apply,upper_pair,lower_pair]

theorem wrong_block (v : DataAt 8) :
    mainBlock (flat P h) coupled 8 (spinFlat 8 v) q8 -
      spinFlat 8 (mainBlock (flat P h) coupled 8 v) q8 = 2 * v p8 := by
  rw [at_cross]
  change phase q8.val * v q8 - phase p8.val * v p8 -
    phase q8.val * mainBlock (flat P h) coupled 8 v q8 = _
  rw [at_cross,wrong8,sign8]
  ring

theorem counter :
    (flat P h).works coupled 8 ∧
    (∀ n, 0 < n → n ≤ 8 → ∀ v, Pass (flat P h) (spinFlat n) (coupled n) n v) ∧
    ¬ reflects (flat P h) coupled 8 := by
  refine ⟨works_eight h,own h,?_⟩
  intro a
  have u := a 6 (by decide) (by decide) (fun _ => 1)
  rw [earlier (by decide : 6 < 8)] at u
  exact missed h u

end VisibleFlow

#print axioms VisibleFlow.own
#print axioms VisibleFlow.at_cross
#print axioms VisibleFlow.wrong_block
#print axioms VisibleFlow.counter
