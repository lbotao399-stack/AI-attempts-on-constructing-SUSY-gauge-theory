import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! The per-side injection used for microscopic support in sampling.md. -/
namespace Overlap.Rough

/-- For a fixed positive side, k counts the distinct labels visited in a
cell. At most one line has no paid support, even with the extra column. -/
theorem distinct_witnesses {ι : Type*} (s : Finset ι) (visits : ι → ℕ) (k : ℕ)
    (hcap : ∀ i ∈ s, visits i ≤ 2)
    (h : k ≤ 1 + ∑ i ∈ s, visits i) : k / 2 ≤ s.card := by
  have h1 : ∑ i ∈ s, visits i ≤ ∑ _i ∈ s, 2 :=
    Finset.sum_le_sum hcap
  rw [Finset.sum_const] at h1
  change _ ≤ s.card * 2 at h1
  omega

theorem delete_members {m n k : ℕ} (hn : n ≤ m) (hc : m ≤ 1+2*k) :
    n / 2 ≤ k := by omega

theorem two_exceptions_fail : ¬ (∀ k j : ℕ, k ≤ 2 + 2*j → k/2 ≤ j) := by
  intro h
  have := h 2 0 (by decide)
  omega

/-- The offset and the ordered-pair losses share the full squared budget. -/
theorem retained {m o a b : ℚ} (hm : m = o-a-b)
    (ha : 8*a ≤ o) (hb : 64*b ≤ o) :
    55*o ≤ 64*m := by linarith

#print axioms Overlap.Rough.distinct_witnesses
#print axioms Overlap.Rough.delete_members
#print axioms Overlap.Rough.two_exceptions_fail
#print axioms Overlap.Rough.retained

end Overlap.Rough
