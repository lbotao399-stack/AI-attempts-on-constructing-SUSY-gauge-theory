import TargetProductReadings.OnePoint
import Paper.Step24

/-! A nonempty family of physical cutoffs meeting the small-support threshold of Step 11. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

open scoped Matrix.Norms.L2Operator

theorem tight_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ c : SU2 → ℝ, IsCutoff c ∧ ∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ ε := by
  let r := min ε (1/1000)
  have hr : 0 < r := lt_min hε (by norm_num)
  let f : ℝ → ℝ := fun t => expNegInvGlue (r^4 - (2-t)^2)
  let c : SU2 → ℝ := fun g => f (Matrix.trace g.val).re
  have hs : ContDiff ℝ ∞ f := (expNegInvGlue.contDiff (n := ⊤)).comp
    (contDiff_const.sub ((contDiff_const.sub contDiff_id).pow 2))
  have hh (g : SU2) (hg : c g ≠ 0) : ‖g.val - 1‖ ≤ r := by
    have hp : 0 < r^4 - (2-(Matrix.trace g.val).re)^2 := by
      by_contra hn
      exact hg (expNegInvGlue.zero_of_nonpos (not_lt.mp hn))
    have ht : ‖g.val-1‖^4 = (2 - (Matrix.trace g.val).re)^2 := by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Paper.size_trace,sq_abs]
    by_contra! h
    have h' := pow_le_pow_left₀ hr.le h.le 4
    linarith
  refine ⟨c,⟨⟨f,hs,fun _ => rfl⟩,fun _ => expNegInvGlue.nonneg _,?_,
    fun g hg => (hh g hg).trans (min_le_right _ _)⟩,
    fun g hg => (hh g hg).trans (min_le_left _ _)⟩
  refine expNegInvGlue.pos_of_pos ?_
  change 0 < r^4 - (2 - (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re)^2
  rw [Matrix.trace_one]
  norm_num
  positivity

theorem centered_cutoffs :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, Centering B c := by
  obtain ⟨B₀,H⟩ := centering_threshold
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,hε,he⟩ := H B hB
  obtain ⟨c,hc,h⟩ := tight_cutoff hε
  exact ⟨c,he c hc h⟩

end
end TargetReconstruction.UniformOrder
