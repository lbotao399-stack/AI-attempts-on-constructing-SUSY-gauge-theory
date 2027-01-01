import TargetUniformOrder.Carrier

/-! One increasing subsequence works on every eventually bounded coordinate of a countable array. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

theorem extract {I : Type} [Countable I] (x : ℕ → I → ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (∃ R : ℝ, ∀ᶠ n in atTop, ‖x n i‖ ≤ R) →
      CauchySeq (fun n => x (φ n) i) := by
  classical
  have normed (i : I) : ∃ R : ℝ, 0 ≤ R ∧
      ((∃ S : ℝ, ∀ᶠ n in atTop, ‖x n i‖ ≤ S) → ∀ᶠ n in atTop, ‖x n i‖ ≤ R) := by
    by_cases h : ∃ S : ℝ, ∀ᶠ n in atTop, ‖x n i‖ ≤ S
    · obtain ⟨S,hS⟩ := h
      exact ⟨max S 0,le_max_right _ _,fun _ => hS.mono fun _ h => h.trans (le_max_left _ _)⟩
    · exact ⟨0,le_rfl,fun e => (h e).elim⟩
  choose R hR hb using normed
  let y := fun n i => if ‖x n i‖ ≤ R i then x n i else 0
  have hk := isCompact_univ_pi (fun i => isCompact_closedBall (0:ℂ) (R i))
  have hy (n : ℕ) : y n ∈ Set.pi univ (fun i => Metric.closedBall (0:ℂ) (R i)) := by
    intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold y
    split
    · assumption
    · rw [norm_zero]
      exact hR i
  obtain ⟨a,_,φ,hφ,ha⟩ := hk.tendsto_subseq hy
  refine ⟨φ,hφ,fun i hi => ?_⟩
  have ht := tendsto_pi_nhds.mp ha i
  have he : Tendsto (fun n => x (φ n) i) atTop (𝓝 (a i)) := by
    apply Tendsto.congr' _ ht
    filter_upwards [hφ.tendsto_atTop.eventually (hb i hi)] with n hn
    exact if_pos hn
  exact he.cauchySeq

end
end TargetReconstruction.UniformOrder
