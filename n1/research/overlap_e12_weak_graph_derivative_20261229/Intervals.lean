import PathVariation

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000


open Finset

/-- Select an aligned block with no break in multiplicity. -/
theorem private_block (s : Finset ℕ) {n k : ℕ} (hk : 0 < k) (hc : s.card < n) :
    ∃ j < n, ∀ x ∈ s, x < j*k ∨ (j+1)*k ≤ x := by
  have h : ¬ range n ⊆ s.image (fun x => x/k) := by
    intro a
    have z := (card_le_card a).trans card_image_le
    rw [card_range] at z
    exact (not_le_of_gt hc) z
  obtain ⟨j,hj,hn⟩ := not_subset.mp h
  refine ⟨j,mem_range.mp hj,fun x hx => ?_⟩
  by_contra! he
  have a : j ≤ x/k := (Nat.le_div_iff_mul_le hk).mpr he.1
  have b : x/k < j+1 := (Nat.div_lt_iff_lt_mul hk).mpr he.2
  exact hn (mem_image.mpr ⟨x,hx,Nat.le_antisymm (Nat.le_of_lt_succ b) a⟩)

variable {α : Type*}

/-- Constancy follows from equality of consecutive multiplicities. -/
theorem on_block (f : ℕ → α) (s : Finset ℕ) (a b : ℕ)
    (hs : ∀ x, x ∉ s → f (x+1) = f x)
    (h : ∀ x ∈ s, x < a ∨ b ≤ x) (l : ℕ) (ha : a ≤ l) (hb : l ≤ b) :
    f l = f a := by
  induction l, ha using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have p : l < b := hb
    have u : l ∉ s := fun w => (h l w).elim (not_lt_of_ge hl) (not_le_of_gt p)
    exact (hs l u).trans (ih p.le)

/-- Apply also to a tuple of all signed multiplicities. -/
theorem constant_interval (f : ℕ → α) (s : Finset ℕ) {n k L : ℕ}
    (hk : 0 < k) (hc : s.card < n) (hl : n*k ≤ L)
    (hs : ∀ x, x ∉ s → f (x+1) = f x) :
    ∃ a, a+k ≤ L ∧ ∀ i ≤ k, f (a+i) = f a := by
  obtain ⟨j,hj,h⟩ := private_block s hk hc
  rw [add_mul, one_mul] at h
  have w := (Nat.mul_le_mul_right k (show j+1 ≤ n from hj)).trans hl
  rw [add_mul, one_mul] at w
  refine ⟨j*k,w,fun i hi => on_block f s _ _ hs h _ (Nat.le_add_right _ _) ?_⟩
  exact Nat.add_le_add_left hi _

theorem reserve_spacing (x y : ℕ) (h : x < y) (gap : ℕ) :
    x*gap + gap ≤ y*gap := by
  simpa only [add_mul, one_mul] using Nat.mul_le_mul_right gap (show x+1 ≤ y from h)

#print axioms Overlap.WeakGraph.private_block
#print axioms Overlap.WeakGraph.on_block
#print axioms Overlap.WeakGraph.constant_interval
#print axioms Overlap.WeakGraph.reserve_spacing

end Overlap.WeakGraph
