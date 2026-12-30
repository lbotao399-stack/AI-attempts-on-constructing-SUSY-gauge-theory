import Mathlib

/-! The startup, common regular and mass steps, and the lower triangular coupling update. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators

def Feedback (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ j N, 0 ≤ u j N) ∧
  (∀ j N, j ≤ N → N ≤ j + 1 → u j N ≤ 2) ∧
  ∀ j N, j + 1 < N → ∃ d : ℕ → ℝ,
    (∀ s, 0 ≤ d s) ∧ (∑ s ∈ Finset.range j, d s) ≤ 1 / 64 ∧
    u j N ≤ max (u (j+1) N / 64)
      (max (max (u (j-1) N) (u j N) / 64)
        (∑ s ∈ Finset.range j, d s * u (s+1) N))

def allowance (j N : ℕ) : ℝ := 4 * (1 / 2 : ℝ) ^ (N - j)

variable {u : ℕ → ℕ → ℝ}

theorem Feedback.impossible (h : Feedback u) (j N : ℕ) (hN : j + 1 < N)
    (hj : 0 < u j N) (back : ∀ t, t ≤ j + 1 → u t N ≤ 2 * u j N) : False := by
  obtain ⟨d,hd,hs,hstep⟩ := h.2.2 j N hN
  have h₁ : u (j+1) N / 64 < u j N := by linarith [back (j+1) le_rfl]
  have h₂ : max (u (j-1) N) (u j N) / 64 < u j N := by
    have : max (u (j-1) N) (u j N) ≤ 2 * u j N :=
      max_le (back _ (by omega)) (by linarith)
    linarith
  have h₃ : (∑ s ∈ Finset.range j, d s * u (s+1) N) < u j N := by
    calc
      _ ≤ ∑ s ∈ Finset.range j, d s * (2 * u j N) := by
          apply Finset.sum_le_sum
          intro s hsj
          have := Finset.mem_range.mp hsj
          exact mul_le_mul_of_nonneg_left (back _ (by omega)) (hd s)
      _ = (∑ s ∈ Finset.range j, d s) * (2 * u j N) := by rw [Finset.sum_mul]
      _ ≤ 1 / 64 * (2 * u j N) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ < _ := by linarith
  exact (not_lt_of_ge hstep) (max_lt h₁ (max_lt h₂ h₃))

theorem allowance_top {j N : ℕ} (hle : j ≤ N) (hh : N ≤ j + 1) :
    2 ≤ allowance j N := by
  unfold allowance
  rcases (show N-j = 0 ∨ N-j = 1 by omega) with h|h <;> norm_num [h]

theorem allowance_earlier {j N : ℕ} (hN : j + 1 < N) (t : ℕ) (ht : t ≤ j+1) :
    allowance t N ≤ 2 * allowance j N := by
  have hp := pow_le_pow_of_le_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num) (show N-(j+1) ≤ N-t by omega)
  unfold allowance
  rw [show N-j = (N-(j+1))+1 by omega,pow_succ]
  linarith

#print axioms TwistedVacuum.Feedback
#print axioms TwistedVacuum.allowance
#print axioms TwistedVacuum.Feedback.impossible
#print axioms TwistedVacuum.allowance_top
#print axioms TwistedVacuum.allowance_earlier

end TwistedVacuum
end
