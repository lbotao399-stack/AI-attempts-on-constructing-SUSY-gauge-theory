import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Complex.Basic

/-! # One subsequence for countably many dual spaces

A separate finite initial segment can fail the norm bound in each space.
The weak-star product is metrizable and compact. Its subsequence works for
every evaluation, even when the test spaces have different domains.
-/
namespace Paper.Occupied
open Filter TopologicalSpace
open scoped Topology

/-- The field may be real or complex. No completeness of the tests is required. -/
theorem common_subseq_dual {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    {ι : Type*} [Countable ι] (E : ι → Type*) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace 𝕜 (E j)] [∀ j, SeparableSpace (E j)]
    (φ : ∀ j, ℕ → E j →L[𝕜] 𝕜) (b : ι → ℝ)
    (h : ∀ j, ∀ᶠ k in atTop, ‖φ j k‖ ≤ b j) :
    ∃ ψ : ∀ j, E j →L[𝕜] 𝕜, ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ j, ‖ψ j‖ ≤ b j ∧ ∀ x : E j, Tendsto (fun k => φ j (u k) x) atTop (𝓝 (ψ j x)) := by
  let K (j : ι) : Set (WeakDual 𝕜 (E j)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (E j)) (b j)
  have hc (j : ι) : IsCompact (K j) := WeakDual.isCompact_closedBall _ _
  letI : ∀ j, CompactSpace (K j) := fun j => isCompact_iff_compactSpace.mp (hc j)
  letI : ∀ j, MetrizableSpace (K j) := fun j =>
    WeakDual.metrizable_of_isCompact 𝕜 (E j) (K j) (hc j)
  have hb (j : ι) : 0 ≤ b j := by
    obtain ⟨k,hk⟩ := (h j).exists
    exact (norm_nonneg _).trans hk
  let f (k : ℕ) (j : ι) : StrongDual 𝕜 (E j) :=
    if ‖φ j k‖ ≤ b j then φ j k else 0
  have hf (k : ℕ) (j : ι) : StrongDual.toWeakDual (f k j) ∈ K j := by
    unfold K
    rw [Set.mem_preimage,StrongDual.toStrongDual_toWeakDual,
      Metric.mem_closedBall,dist_zero_right]
    unfold f
    split
    · assumption
    · rw [norm_zero]
      exact hb j
  let F (k : ℕ) (j : ι) : K j := ⟨StrongDual.toWeakDual (f k j),hf k j⟩
  obtain ⟨w,u,hu,hw⟩ := CompactSpace.tendsto_subseq F
  refine ⟨fun j => (w j).val.toStrongDual,u,hu,fun j => ⟨?_,?_⟩⟩
  · have hwj : (w j).val.toStrongDual ∈ Metric.closedBall (0 : StrongDual 𝕜 (E j)) (b j) :=
      (w j).property
    rwa [Metric.mem_closedBall,dist_zero_right] at hwj
  · intro x
    have he : Continuous (fun v : ∀ i, K i => (v j).val x) :=
      (WeakDual.eval_continuous x).comp (continuous_subtype_val.comp (continuous_apply j))
    refine ((he.tendsto w).comp hw).congr' ?_
    filter_upwards [hu.tendsto_atTop.eventually (h j)] with k hk
    change f (u k) j x = φ j (u k) x
    rw [show f (u k) j = φ j (u k) from if_pos hk]

/-- Specialization to complex functionals on a countable family of test spaces. -/
theorem common_subseq {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)] [∀ j, SeparableSpace (E j)]
    (φ : ∀ j, ℕ → E j →L[ℂ] ℂ) (b : ι → ℝ)
    (h : ∀ j, ∀ᶠ k in atTop, ‖φ j k‖ ≤ b j) :
    ∃ ψ : ∀ j, E j →L[ℂ] ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ j, ‖ψ j‖ ≤ b j ∧ ∀ x : E j, Tendsto (fun k => φ j (u k) x) atTop (𝓝 (ψ j x)) :=
  common_subseq_dual E φ b h

end Paper.Occupied
