import Endpoint.Decay

/-! One free last slot, or no free slot. All remaining uncut arguments stay in the same normed output space. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}
variable {A t X : ℝ} {d : ℕ}

theorem propagation (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (h₀ : ‖Y []‖ ≤ X) (l : List α) (hd : d ≤ 1)
    (hl : eligible (charged w p b (A*t)) l)
    (h₁ : ∀ x ∈ l, value w Y [x] ≤ A*t^d*X) :
    value w Y l ≤ bound A t X d l.length := by
  have s := (norm_nonneg _).trans h₀
  refine scaled_bound hw h hc (mul_nonneg (zero_le_one.trans ha) ht)
    (bound A t X d) ?_ (two_step ha ht hs s d) l hl ?_
  · simpa [bound, show d/2 = 0 by omega] using h₀
  intro x hx
  simpa only [bound, show (1+d)/2 = d by omega,Nat.factorial_one,Nat.cast_one,
    one_mul,pow_one] using h₁ x hx

theorem all_slots (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (l : List α) (hl : ∀ i ∈ l, charged w p b (A*t) i) :
    value w Y l ≤ bound A t ‖Y []‖ 1 l.length := by
  refine propagation ha ht hs hw h hc le_rfl l le_rfl (eligible_all hl) ?_
  intro i hi
  rw [pow_one]
  exact first hw h hc (hl i hi)

theorem one_free (ha : 1 ≤ A) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (l : List α) (hl : ∀ i ∈ l, charged w p b (A*t) i) (z : α) :
    value w Y (l ++ [z]) ≤
      bound A t (‖Y []‖ + value w Y [z]) 0 (l.length+1) := by
  have hq := zero_le_one.trans ha
  have e := value_pos hw Y [z]
  rw [show l.length + 1 = (l++[z]).length by simp]
  refine propagation ha ht hs hw h hc (le_add_of_nonneg_right e) _
    zero_le_one (eligible_last hl z) ?_
  intro i hi
  rw [pow_zero,mul_one]
  rcases List.mem_append.mp hi with q|q
  · refine (first hw h hc (hl i q)).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right hq hs) (le_add_of_nonneg_right e)
      (norm_nonneg _) hq
  obtain rfl := List.mem_singleton.mp q
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) e) ha)

#print axioms Endpoint.propagation
#print axioms Endpoint.all_slots
#print axioms Endpoint.one_free

end Endpoint
end
