-- SPDX-License-Identifier: Apache-2.0
import OctoberMarkedPushIntegral
import YM.RG.History

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {G : Gauge} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The measured discrepancy of any signed source is the sum of its integrated
    one-step residuals on the original October history. -/
theorem history_source_balance (A : History G) (N p : ℕ)
    (F : (k : ℕ) → Config G (A.S.side k p) → X)
    (hf : ∀ k, k ≤ N → Integrable (F k) (prior G (A.S.side k p)))
    {m : ℕ} (hm : m ≤ N) :
    (∫ V, F m V ∂prior G (A.S.side m p)) - (∫ U, F N U ∂prior G (A.S.side N p)) =
      ∑ k ∈ Finset.Ico m N, ∫ V, F k V -
        (A.levels.clock.op k p).push (A.β N p (k+1)) (F (k+1)) V ∂prior G (A.S.side k p) := by
  induction hm using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, ← ih]
    have h := A.levels.transition_mass k p (A.β N p (k+1))
    rw [integral_sub (hf k hk.le) (StepData.push_integrable h _ (hf _ hk)),
      recovered_push_integral h _ (hf _ hk)]
    abel

/-- Prefix-dependent errors may cancel as vectors before a norm is taken. -/
theorem history_integral_error_le (A : History G) (N p : ℕ)
    (F : (k : ℕ) → Config G (A.S.side k p) → X)
    (hf : ∀ k, k ≤ N → Integrable (F k) (prior G (A.S.side k p)))
    {m : ℕ} (hm : m ≤ N) :
    ‖(∫ V, F m V ∂prior G (A.S.side m p)) - (∫ U, F N U ∂prior G (A.S.side N p))‖ ≤
      ∑ k ∈ Finset.Ico m N, ‖∫ V, F k V -
        (A.levels.clock.op k p).push (A.β N p (k+1)) (F (k+1)) V ∂prior G (A.S.side k p)‖ := by
  rw [history_source_balance A N p F hf hm]
  exact norm_sum_le _ _

theorem recovered_partition_eq (A : History G) (h : A.Selected) (N p m : ℕ) (hv : m ≤ N) :
    (∫ U, (A.rep N p m).eval U ∂prior G (A.S.side m p)) =
      partition G (A.S.side N p) (A.β N p N) := by
  have hf (k : ℕ) (hk : k ≤ N) : Integrable (A.rep N p k).eval (prior G (A.S.side k p)) := ((A.rep N p k).envelope (h.represents N p k hk).good).integrable _
  have exactSum := history_source_balance A N p (fun k => (A.rep N p k).eval) hf hv
  have zeroTerm (k : ℕ) (hk : k ∈ Finset.Ico m N) :
      (∫ V, (A.rep N p k).eval V -
        (A.levels.clock.op k p).push (A.β N p (k+1)) (A.rep N p (k+1)).eval V
        ∂prior G (A.S.side k p)) = 0 := by
    rw [(h.steps N p k (Finset.mem_Ico.mp hk).2).1]
    simp
  rw [Finset.sum_eq_zero zeroTerm, sub_eq_zero] at exactSum
  rw [exactSum, (h.starts N p).2]
  rfl

#print axioms history_source_balance
#print axioms history_integral_error_le
#print axioms recovered_partition_eq
end OctoberRecovery
