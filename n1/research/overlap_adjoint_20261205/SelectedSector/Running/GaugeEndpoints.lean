import SelectedSector.FitBoundary

/-! Gauge contribution, Occupied running (1)–(2). The two restricted
cuts differ by the original fixed ratio. Multiply the cut before
taking limits, so that all internal endpoints cancel. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


theorem gauge_sum (n : ℕ) {L C : ℝ} (hL : 0 < L) (u : ℕ → ℝ)
    (H : ℕ → ℝ → ℝ)
    (bounded : ∀ j ≤ n, ∀ᶠ d in 𝓝[>] (0:ℝ), |H j d| ≤ C)
    (step : ∀ j < n, Tendsto (fun d => H (j+1) d - H j (L*d)) (𝓝[>] (0:ℝ))
      (𝓝 (u j + 11 * Real.log L / (3 * Real.pi^2)))) :
    |(∑ j ∈ Finset.range n, u j) + n * (11 * Real.log L / (3 * Real.pi^2))| ≤ 2*C := by
  let a (j : ℕ) (d : ℝ) := L ^ (n-j) * d
  have hs (j : ℕ) : Tendsto (a j) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero] using
        ((tendsto_const_nhds (x := L^(n-j))).mul
          (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun d => d) (𝓝[>] (0:ℝ)) (𝓝 0)))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact mul_pos (pow_pos hL _) (show 0 < d from hd)
  have hm : Tendsto (fun d => ∑ j ∈ Finset.range n,
        (H (j+1) (a (j+1) d) - H j (a j d))) (𝓝[>] (0:ℝ))
        (𝓝 (∑ j ∈ Finset.range n, (u j + 11 * Real.log L / (3 * Real.pi^2)))) := by
    apply tendsto_finset_sum
    intro j hj
    have h := Finset.mem_range.mp hj
    refine ((step j h).comp (hs (j+1))).congr' (Eventually.of_forall fun d => ?_)
    have he : a j d = L * a (j+1) d := by
      dsimp only [a]
      rw [show n-j = n-(j+1)+1 by omega,pow_succ', mul_assoc]
    simp only [Function.comp_apply,he]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hm
  apply le_of_tendsto hm.abs
  filter_upwards [(hs 0).eventually (bounded 0 (Nat.zero_le _)),
    (hs n).eventually (bounded n le_rfl)] with d h₀ hn
  rw [Finset.sum_range_sub (fun j => H j (a j d))]
  exact (abs_sub _ _).trans (by linarith)

#print axioms XuGap.SelectedSector.gauge_sum
end XuGap.SelectedSector
