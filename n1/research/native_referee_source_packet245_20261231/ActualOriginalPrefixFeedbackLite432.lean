import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
namespace ActualOriginalPrefixFeedbackLite432
open scoped BigOperators
def Feedback (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ j N, 0 ≤ u j N) ∧
  (∀ j N, j ≤ N → N ≤ j + 1 → u j N ≤ 2) ∧
  ∀ j N, j + 1 < N → ∃ d : ℕ → ℝ,
    (∀ s, 0 ≤ d s) ∧ (∑ s ∈ Finset.range j, d s) ≤ 1 / 64 ∧
    u j N ≤ max (u (j+1) N / 64)
      (max (max (u (j-1) N) (u j N) / 64)
        (∑ s ∈ Finset.range j, d s * u (s+1) N))

def actualPrefixError (e : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, N => e 0 N
  | j+1, N => max (actualPrefixError e j N) (e (j+1) N)
theorem actualPrefixError_le (e : ℕ → ℕ → ℝ) {j N : ℕ} {B : ℝ}
    (h : ∀ l ≤ j, e l N ≤ B) :
    actualPrefixError e j N ≤ B := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    exact max_le (ih (fun l hl => h l (by omega))) (h _ le_rfl)
theorem actualPrefixError_mem (e : ℕ → ℕ → ℝ)
    {l j N : ℕ} (h : l ≤ j) : e l N ≤ actualPrefixError e j N := by
  induction j with
  | zero =>
    have h' : l=0 := by omega
    subst l
    exact le_rfl
  | succ j ih =>
    by_cases h' : l ≤ j
    · exact (ih h').trans (le_max_left _ _)
    · have he : l=j+1 := by omega
      subst l
      exact le_max_right _ _
theorem actualPrefixError_feedback {e : ℕ → ℕ → ℝ}
    (h : Feedback e) (hunit : ∀ j N, j ≤ N → e j N ≤ 2) :
    Feedback (actualPrefixError e) := by
  refine ⟨fun j N => (h.1 0 N).trans (actualPrefixError_mem e (Nat.zero_le j)),
    (fun j N hj _ => actualPrefixError_le e (fun l hl => hunit l N (hl.trans hj))), ?_⟩
  intro j N hj
  let U := actualPrefixError e (j+1) N
  have hU : 0 ≤ U := (h.1 0 N).trans (actualPrefixError_mem e (Nat.zero_le (j+1)))
  have hlocal : actualPrefixError e j N ≤ U / 64 := by
    apply actualPrefixError_le
    intro l hl
    obtain ⟨d,hd,hs,hstep⟩ := h.2.2 l N (by omega)
    have hnext : e (l+1) N ≤ U := actualPrefixError_mem e (by omega)
    have hprev : e (l-1) N ≤ U := actualPrefixError_mem e (by omega)
    have hcur : e l N ≤ U := actualPrefixError_mem e (by omega)
    have hc : (∑ s ∈ Finset.range l, d s * e (s+1) N) ≤ U / 64 := by
      calc
        _ ≤ ∑ s ∈ Finset.range l, d s * U := by
          apply Finset.sum_le_sum
          intro s hs
          have hh := Finset.mem_range.mp hs
          exact mul_le_mul_of_nonneg_left
            (actualPrefixError_mem e (show s+1 ≤ j+1 by omega)) (hd s)
        _ = (∑ s ∈ Finset.range l, d s) * U := by rw [Finset.sum_mul]
        _ ≤ (1 / 64) * U := mul_le_mul_of_nonneg_right hs hU
        _ = U / 64 := by ring
    refine hstep.trans (max_le ?_ (max_le ?_ hc))
    · linarith
    · have hm : max (e (l-1) N) (e l N) ≤ U := max_le hprev hcur
      linarith
  refine ⟨fun _ => 0,fun _ => le_rfl,by simp,?_⟩
  exact hlocal.trans (le_max_left _ _)
end ActualOriginalPrefixFeedbackLite432
end

#print axioms ActualOriginalPrefixFeedbackLite432.actualPrefixError_feedback
