import SummableTests

/-!
# Varying assignments from the common linear estimate

Continuity on each retained assignment follows from the *sum* estimate.
The finite set of retained assignments can change at each cutoff.
-/
noncomputable section
open Finset Filter Topology
namespace E07.Review

variable {A B U 𝕜 V X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- There is no independent continuity hypothesis. Maps off the retained
list do not enter the argument and may be discontinuous. -/
theorem linear_to_assigned (s : Finset A) (T : A → X →ₗ[𝕜] V)
    (ψ : B → X) (f : U → X) (c : U → B → 𝕜)
    (e : B → ℝ) (b : ℝ)
    (common : ∀ x : X, ∑ i ∈ s, ‖T i x‖ ≤ b * ‖x‖)
    (basis : ∀ u, HasSum (fun j => c u j • ψ j) (f u))
    (he : ∀ j, 0 ≤ e j) (hc : ∀ u j, ‖c u j‖ ≤ e j)
    (hs : Summable fun j => e j * ‖ψ j‖) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖T i (f u)‖)) ≤ b * ∑' j, e j * ‖ψ j‖ := by
  classical
  have bounded (i : A) (hi : i ∈ s) (x : X) : ‖T i x‖ ≤ b * ‖x‖ :=
    (single_le_sum (fun k _ => norm_nonneg (T k x)) hi).trans (common x)
  let L (i : A) : X →L[𝕜] V :=
    if h : i ∈ s then (T i).mkContinuous b (bounded i h) else 0
  have same (i : A) (hi : i ∈ s) (x : X) : L i x = T i x := by
    simp only [L,dif_pos hi]
    rfl
  have hL (x : X) : ∑ i ∈ s, ‖L i x‖ ≤ b * ‖x‖ := by
    apply le_trans _ (common x)
    exact sum_le_sum (fun i hi => le_of_eq (congrArg norm (same i hi x)))
  apply le_trans _ (common_to_assigned s L ψ f c e b hL basis he hc hs)
  refine sum_le_sum fun i hi => ?_
  simp only [same i hi, le_refl]

/-- The common loss can tend to zero while the assignments change or grow.
The test family and its summable basis bound stay fixed. -/
theorem assigned_limit {N : Type*} (l : Filter N) (s : N → Finset A)
    (T : N → A → X →ₗ[𝕜] V) (ψ : B → X) (f : U → X) (c : U → B → 𝕜)
    (e : B → ℝ) (b : N → ℝ)
    (common : ∀ n x, ∑ i ∈ s n, ‖T n i x‖ ≤ b n * ‖x‖)
    (basis : ∀ u, HasSum (fun j => c u j • ψ j) (f u))
    (he : ∀ j, 0 ≤ e j) (hc : ∀ u j, ‖c u j‖ ≤ e j)
    (hs : Summable fun j => e j * ‖ψ j‖) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, sSup (Set.range (fun u => ‖T n i (f u)‖))) l (𝓝 0) := by
  have upper : Tendsto (fun n => b n * ∑' j, e j * ‖ψ j‖) l (𝓝 0) := by
    simpa only [zero_mul] using hb.mul_const (∑' j, e j * ‖ψ j‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_
    (fun n => linear_to_assigned (s n) (T n) ψ f c e (b n) (common n) basis he hc hs)
  intro n
  apply sum_nonneg
  intro i _
  apply Real.sSup_nonneg
  rintro _ ⟨u,rfl⟩
  exact norm_nonneg _

#print axioms E07.Review.linear_to_assigned
#print axioms E07.Review.assigned_limit

end E07.Review
