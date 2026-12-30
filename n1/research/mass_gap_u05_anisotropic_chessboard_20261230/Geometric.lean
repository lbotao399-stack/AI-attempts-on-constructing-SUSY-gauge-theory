import Mathlib

/-! Sparse exponential control of a nonnegative log-convex sequence, including a zero first term. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {x : ℕ → ℝ} {B C r : ℝ} {M : ℕ}
def LogBound (x : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ ∀ k, x (k+1)^2 ≤ x k * x (k+2)

theorem LogBound.growth (h : LogBound x) (p : 0 < x 0) (q : 0 < r)
    (a : x 0 * r ≤ x 1) (k : ℕ) : x 0 * r^k ≤ x k ∧ x k * r ≤ x (k+1) := by
  induction k with
  | zero => exact ⟨by simp,a⟩
  | succ k ih =>
    have b : 0 < x k := (mul_pos p (pow_pos q k)).trans_le ih.1
    constructor
    · rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih.1 q.le).trans ih.2
    · apply le_of_mul_le_mul_left _ b
      calc
        _ = x k * r * x (k+1) := by ring
        _ ≤ x (k+1)^2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ih.2 (h.1 _)
        _ ≤ _ := h.2 k

theorem LogBound.first (h : LogBound x) (hm : 0 < M) (hb : 0 < B)
    (cap : ∀ j, x (j*M) ≤ C * B^(j*M)) : x 1 ≤ x 0 * B := by
  by_contra! z
  have p : 0 < x 0 := by
    by_contra! hn
    have h' := le_antisymm hn (h.1 0)
    have g := h.2 0
    rw [h',zero_mul] at z g
    exact not_le_of_gt (pow_pos z 2) g
  have c : 0 < C := p.trans_le (by simpa using cap 0)
  let r := x 1 / x 0
  have e : B < r := (lt_div_iff₀ p).2 (by rwa [mul_comm])
  have q := hb.trans e
  have a : x 0 * r ≤ x 1 := by unfold r;rw [mul_div_cancel₀ _ p.ne']
  have s : B/r < 1 := (div_lt_one q).2 e
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos p c) s
  have lo := (h.growth p q a (k*M)).1.trans (cap k)
  have hi := (pow_le_pow_of_le_one (div_pos hb q).le s.le
    (Nat.le_mul_of_pos_right k hm)).trans_lt hk
  rw [div_pow] at hi
  have v := (div_lt_div_iff₀ (pow_pos q (k*M)) c).mp hi
  rw [mul_comm _ C] at v
  exact not_le_of_gt v lo

#print axioms StripBound.LogBound
#print axioms StripBound.LogBound.growth
#print axioms StripBound.LogBound.first

end StripBound
end
