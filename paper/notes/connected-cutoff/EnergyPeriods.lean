import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Contracting the supremum of the normalized trace deficit over the period hierarchy -/
namespace Paper
open Filter
open scoped Topology
noncomputable section

theorem energy_period_decay {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {U E : ℕ → ℝ} (hu : ∀ i, 0 ≤ U i) (he : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, U (i+k) ≤ r * U i + E i) :
    Tendsto U atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hhalf := half_pos hε
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (h.and (he.eventually (gt_mem_nhds (show 0 < (1-r)*(ε/2) by
      exact mul_pos (sub_pos.mpr hr') hhalf))))
  let M := ∑ i ∈ Finset.range (n+k), U i
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => hu _
  have hb (i : ℕ) : U i ≤ M + ε/2 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < n+k
      · exact (Finset.single_le_sum (f:=U) (fun _ _ => hu _)
          (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_right hhalf.le)
      obtain ⟨hs,ht⟩ := hn (i-k) (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ i)] at hs
      have hd := mul_le_mul_of_nonneg_left (ih (i-k) (by omega)) hr
      linarith [mul_le_of_le_one_left hM hr'.le]
  have hb' (j : ℕ) : ∀ i, n + k*j ≤ i → U i ≤ r^j*M + ε/2 := by
    induction j with
    | zero => simpa using fun i (_ : n ≤ i) => hb i
    | succ j ih =>
      intro i hi
      rw [Nat.mul_succ] at hi
      obtain ⟨hs,ht⟩ := hn (i-k) (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ i)] at hs
      have hd := mul_le_mul_of_nonneg_left (ih (i-k) (by omega)) hr
      rw [pow_succ]
      linarith
  have hl : Tendsto (fun j : ℕ => r^j*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const M
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hhalf)).exists
  refine ⟨n+k*j,fun i hi => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hu i)]
  linarith [hb' j i hi]

end
end Paper
