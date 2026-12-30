import TwistedVacuum.Feedback
import TwistedVacuum.Envelope

/-! Comparison by the maximum of the excess over a geometric barrier. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}

variable {u : ℕ → ℕ → ℝ}

theorem Feedback.rate (h : Feedback u) (s N : ℕ) (hs : s ≤ N) :
    u s N ≤ allowance s N := by
  let F := fun j => u j N - allowance j N
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (N+1)) F
    ⟨s, Finset.mem_range.mpr (by omega)⟩
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_contra! bad
  have hh : allowance j N < u j N := by
    have := hmax s (Finset.mem_range.mpr (by omega))
    dsimp [F] at this
    linarith
  by_cases hN : j + 1 < N
  · have hp : 0 < allowance j N := by unfold allowance; positivity
    apply h.impossible j N hN (hp.trans hh)
    intro t ht
    have := hmax t (Finset.mem_range.mpr (by omega))
    dsimp [F] at this
    linarith [allowance_earlier hN t ht]
  exact (not_le.mpr hh) ((h.2.1 j N hj' (by omega)).trans (allowance_top hj' (by omega)))

theorem allowance_limit (s : ℕ) : Tendsto (allowance s) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  simpa only [mul_zero] using (h.comp (tendsto_sub_atTop_nat s)).const_mul (4 : ℝ)

theorem Feedback.zero (h : Feedback u) (s : ℕ) : Tendsto (u s) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (h.1 s)) ?_ (allowance_limit s)
  filter_upwards [eventually_ge_atTop s] with N hn
  exact h.rate s N hn

theorem Feedback.close {a b : Arrays X} (h : Feedback u)
    (hfit : ∀ s N, s ≤ N → dist (a s N) (b s N) ≤ u s N) : Close a b := by
  intro s
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg) ?_ (h.zero s)
  filter_upwards [eventually_ge_atTop s] with N hn
  exact hfit s N hn

#print axioms TwistedVacuum.Feedback.rate
#print axioms TwistedVacuum.allowance_limit
#print axioms TwistedVacuum.Feedback.zero
#print axioms TwistedVacuum.Feedback.close

end TwistedVacuum
end
