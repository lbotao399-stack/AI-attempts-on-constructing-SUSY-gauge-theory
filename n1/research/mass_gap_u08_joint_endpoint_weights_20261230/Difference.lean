import Endpoint.Lift

/-! Inclusion and exclusion on positions. The zero anchor need not be an attained height. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {ι : Type} [DecidableEq ι]

def diff (f : Finset ι → ℂ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, (-1:ℂ)^(s.card - t.card) * f t

omit [DecidableEq ι] in
theorem diff_empty (f : Finset ι → ℂ) : diff f ∅ = f ∅ := by simp [diff]

theorem diff_step (f : Finset ι → ℂ) (s : Finset ι) {a : ι} (h : a ∉ s) :
    diff f (insert a s) = diff (fun t => f (insert a t) - f t) s := by
  rw [diff,sum_powerset_insert h,← sum_add_distrib,diff]
  apply sum_congr rfl
  intro t ht
  have e := mem_powerset.mp ht
  have z : a ∉ t := fun y => h (e y)
  have k := card_le_card e
  rw [card_insert_of_not_mem h,card_insert_of_not_mem z, Nat.add_sub_add_right,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,pow_succ]
  ring

theorem recover (s : Finset ι) (f : Finset ι → ℂ) :
    ∑ t ∈ s.powerset, diff f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [diff_empty]
  | @insert a s h ih =>
    rw [sum_powerset_insert h,ih]
    have e : (∑ t ∈ s.powerset, diff f (insert a t)) =
        ∑ t ∈ s.powerset, diff (fun u => f (insert a u) - f u) t := by
      exact sum_congr rfl fun t ht => diff_step _ _ fun y => h ((mem_powerset.mp ht) y)
    rw [e,ih,add_sub_cancel]

def restrictZero {β : Type} (z : ι → β) (s : Finset ι) (i : ι) : Option β :=
  if i ∈ s then some (z i) else none

variable {β : Type} (f : (ι → Option β) → ℂ)

def anchored (s : Finset ι) (z : ι → β) := diff (fun t => f (restrictZero z t)) s

theorem depends (s : Finset ι) {z y : ι → β} (h : ∀ i ∈ s, z i = y i) :
    anchored f s z = anchored f s y := by
  refine sum_congr rfl fun t ht => ?_
  have e : restrictZero z t = restrictZero y t := by
    funext i
    unfold restrictZero
    split
    · rw [h _ ((mem_powerset.mp ht) (by assumption))]
    rfl
  exact congrArg (fun v => (-1:ℂ)^(s.card-t.card) * f v) e

theorem full [Fintype ι] (z : ι → β) :
    ∑ s ∈ (univ : Finset ι).powerset, anchored f s z = f (fun i => some (z i)) := by
  unfold anchored
  rw [recover]
  apply congrArg f
  funext i
  simp [restrictZero]

#print axioms Endpoint.diff
#print axioms Endpoint.diff_empty
#print axioms Endpoint.diff_step
#print axioms Endpoint.recover
#print axioms Endpoint.restrictZero
#print axioms Endpoint.anchored
#print axioms Endpoint.depends
#print axioms Endpoint.full

end Endpoint
end
