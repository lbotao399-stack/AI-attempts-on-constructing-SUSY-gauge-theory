import VisibleFlow.Spill
import VisibleFlow.Criteria

/-! The visible and array conditions really differ on a successful layer. The additional incoming column at eight intertwines on the entire response space. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LevelFlow (mainBlock restBlock)
open scoped Classical
variable {P : Symbol} (h : AtOrigin P)

theorem reflects_seven : reflects (flat P h) coupled 7 := by
  intro n p k v
  have r (w : DataAt n) : Seen (flat P h) 7 (coupled n w) (flatColumn n w) := by
    rw [earlier (Nat.lt_succ.mpr k)]
    by_cases e : n = 6
    · subst n;exact short_row h w
    · rw [changed,Function.update_of_ne e]
      exact Eq.refl _
  unfold Pass
  refine (r v).rotate.trans ?_
  rw [flat_turn h n v]
  exact (r _).symm

theorem eight_turn : (flat P h).intertwines coupled 8 := by
  intro v
  rw [at_eight,at_eight,map_add,flat_turn h 8 v,flat_turn h 6 (lowerRow v)]
  change _ + flatColumn 6 (spinFlat 6 (lowerRow v)) = _ + flatColumn 6 (lowerRow (spinFlat 8 v))
  rw [down_spin]

theorem high_value (v : DataAt 6) : changed 6 v 0 q8.val = v p6 := by
  rw [at_six,Pi.add_apply,Pi.add_apply,flat_at,flat_at,
    dif_neg (show weight q8.val ≠ 6 by rw [q8.property];decide),
    dif_pos q8.property,if_pos rfl,zero_add,upper_pair]

theorem missed : ¬ Pass (flat P h) (spinFlat 6) (changed 6) 8 (fun _ => 1) := by
  intro e
  have u := (bare_pass _ _ _ _).mp e () 0 q8.val (by
    change retain true 8 [] 0 q8.val
    exact ⟨Or.inr (List.cons_ne_nil _ _),by simp [ReadingFit.total,curvature,q8.property,mass_zero],
      Or.inl rfl⟩)
  change changed 6 (spinFlat 6 _) 0 q8.val = phase q8.val * changed 6 _ 0 q8.val at u
  rw [high_value,high_value,wrong8] at u
  change phase p6.val * 1 = 1 * 1 at u
  rw [sign6] at u
  norm_num at u

theorem not_symmetric : ¬ (flat P h).symmetry coupled 7 := by
  intro e
  apply missed h
  have k := e 6 (by decide) (by decide)
  specialize k (fun _ => 1)
  rw [earlier (by decide : 6 < 8)] at k
  exact congrArg (readings (flat P h).read true 8) k

end VisibleFlow

#print axioms VisibleFlow.reflects_seven
#print axioms VisibleFlow.eight_turn
#print axioms VisibleFlow.high_value
#print axioms VisibleFlow.missed
#print axioms VisibleFlow.not_symmetric
