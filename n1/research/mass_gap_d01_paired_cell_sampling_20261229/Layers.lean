import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000


/-!
Take a list of compressions, largest initial set first in
application order. The error estimate does not require the
projections to commute. A later compression interior to a
fixed initial set preserves any rank bound there.
-/

variable {E F : Type*}

def compressAll (l : List (E → E)) (v : E) := l.foldr (fun f x ↦ f x) v

theorem prefix_error [NormedAddCommGroup E]
    (l : List (E → E)) (v : E) (ε : ℝ)
    (con : ∀ f ∈ l, ∀ x y, ‖f x - f y‖ ≤ ‖x - y‖)
    (error : ∀ f ∈ l, ‖v - f v‖ ≤ ε) :
    ‖v - compressAll l v‖ ≤ l.length * ε := by
  induction l with
  | nil => simp [compressAll]
  | cons f l ih =>
    have a : ‖v - f v‖ ≤ ε := error f (by simp)
    have b := (con f (by simp) v (compressAll l v)).trans
      (ih (fun g hg ↦ con g (List.mem_cons_of_mem f hg))
          (fun g hg ↦ error g (List.mem_cons_of_mem f hg)))
    have t := norm_add_le (v - f v) (f v - f (compressAll l v))
    rw [sub_add_sub_cancel] at t
    change ‖v - f (compressAll l v)‖ ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A compression strictly inside a prefix acts through its
    restriction. The factor can be unrelated on the exterior. -/
theorem nested_factors (s : E → F) (l : List (E → E))
    (inside : ∀ f ∈ l, ∃ g : F → F, ∀ x, s (f x) = g (s x)) :
    ∃ g : F → F, ∀ x, s (compressAll l x) = g (s x) := by
  induction l with
  | nil => exact ⟨id, fun _ ↦ rfl⟩
  | cons f l ih =>
    obtain ⟨a, ha⟩ := inside f (by simp)
    obtain ⟨b, hb⟩ := ih (fun g hg ↦ inside g (List.mem_cons_of_mem f hg))
    exact ⟨a ∘ b, fun x ↦ (ha _).trans (congrArg a (hb x))⟩

theorem layer_witness {ι : Type*} (s : Finset ι) (level : ι → ℕ)
    (many : 2 ≤ s.card)
    (cap : (s.filter fun i ↦ level i < s.card / 2).card ≤ 2 * (s.card / 2) - 1) :
    ∃ i ∈ s, s.card / 2 ≤ level i := by
  by_contra! h
  rw [Finset.filter_true_of_mem h] at cap
  omega

theorem top_index (M : ℕ) :
    33 + 4 * M ≤ 17 * ((33 + 4*M + 16)/17) := by omega

#print axioms Overlap.CellPairs.compressAll
#print axioms Overlap.CellPairs.prefix_error
#print axioms Overlap.CellPairs.nested_factors
#print axioms Overlap.CellPairs.layer_witness
#print axioms Overlap.CellPairs.top_index

end Overlap.CellPairs
