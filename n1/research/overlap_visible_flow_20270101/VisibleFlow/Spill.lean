import VisibleFlow.Six
import VisibleFlow.Bare
import VisibleFlow.Eliminate

/-! Perturb only the weight-six column in a weight-eight coordinate. Every lower response is unchanged for any band projection with the prescribed origin. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LevelFlow (mainBlock restBlock)
open scoped Classical
variable {P : Symbol} (h : AtOrigin P)

def changed : Family DataAt ArrayRow :=
  Function.update flatColumn 6 (flatColumn 6 + (flatColumn 8).comp raiseRow)

def coupled : Family DataAt ArrayRow :=
  Function.update changed 8 (flatColumn 8 + (flatColumn 6).comp lowerRow)

theorem at_six (v : DataAt 6) : changed 6 v = flatColumn 6 v + flatColumn 8 (raiseRow v) := by
  rw [changed,Function.update_self]
  rfl

theorem at_eight (v : DataAt 8) : coupled 8 v = flatColumn 8 v + flatColumn 6 (lowerRow v) := by
  rw [coupled,Function.update_self]
  rfl

theorem earlier {n : ℕ} (u : n < 8) : coupled n = changed n :=
  Function.update_of_ne u.ne _ _

theorem short_row (v : DataAt 6) :
    Seen (flat P h) 7 (changed 6 v) (flatColumn 6 v) := by
  rw [Seen,at_six,map_add]
  have e : readings (flat P h).read true 7 (flatColumn 8 (raiseRow v)) = 0 := by
    funext i l
    apply flat_lower h 8 _ _ l.val
    exact l.property.trans_lt (Nat.lt_succ.mpr (level_le i))
  rw [e,add_zero]

theorem norm_changed (n : ℕ) : normalized (flat P h).read n (changed n) := by
  have c := normalized_iff.mpr (flat_valid h n)
  by_cases a : n = 6
  · subst n
    exact ⟨fun v => ((short_row h v).point 6 (by decide) 0
      (by simp [mass_zero])).trans (c.1 v),fun v => ((short_row h v).list
      (show 6 ≤ 7 by decide)).trans (c.2 v)⟩
  · rw [changed,Function.update_of_ne a]
    exact c

theorem works_changed (s : ℕ) : (flat P h).works changed s :=
  normalized_works (fun n _ _ => norm_changed h n)

theorem works_seven : (flat P h).works coupled 7 :=
  normalized_works fun n _ u => by rw [earlier (Nat.lt_succ.mpr u)];exact norm_changed h n

end VisibleFlow

#print axioms VisibleFlow.at_six
#print axioms VisibleFlow.at_eight
#print axioms VisibleFlow.earlier
#print axioms VisibleFlow.short_row
#print axioms VisibleFlow.norm_changed
#print axioms VisibleFlow.works_changed
#print axioms VisibleFlow.works_seven
