import OsDyadic
import OsPush
import OsUniform

/-!
# Translation inequalities for every finite linear combination
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : (W →₀ ℂ) →ₗ[ℂ] H} {K : W → W → ℂ}

theorem contraction (a : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v)
    (B : ℝ≥0 → W → W) (z : B 0 = id)
    (d : ∀ t i j, K (B t i) (B t j) = K i (B (t+t) j))
    (b : ∀ i j, ∃ C : ℝ, ∀ t, ‖K i (B t j)‖ ≤ C) (u : W →₀ ℂ) :
    ∀ t, ‖q (push (B t) u)‖ ≤ ‖q u‖ := by
  let f := fun t => ‖q (push (B t) u)‖
  have n : f 0 = ‖q u‖ := by unfold f;rw [z,push_id]
  have e (t) : ⟪q (push (B t) u),q (push (B t) u)⟫_ℂ = ⟪q u,q (push (B (t+t)) u)⟫_ℂ := by
    rw [a,a,moving,moving_right]
    exact congrArg (fun k => form k u u) (funext fun i => funext fun j => d t i j)
  have y (t) : f t ^ 2 = ‖⟪q u,q (push (B (t+t)) u)⟫_ℂ‖ := by
    rw [← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
      (norm_nonneg _)]
  obtain ⟨C,k⟩ := uniform (fun t i j => K i (B t j)) b u u
  have c : ∃ D, ∀ t, f t ≤ D := by
    refine ⟨C+1,fun t => ?_⟩
    have l : f t ^ 2 ≤ C := by
      rw [y,a,moving_right]
      exact k (t+t)
    nlinarith [sq_nonneg (f t - 1)]
  have m (t) : f t ^ 2 ≤ f 0 * f (t+t) := by
    rw [y,n]
    exact norm_inner_le_norm _ _
  intro t
  exact (bounded_dyadic f (fun _ => norm_nonneg _) c m t).trans_eq n

theorem same_norm (a : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v)
    (A : W → W) (d : ∀ i j, K (A i) (A j) = K i j) (u : W →₀ ℂ) :
    ‖q (push A u)‖ = ‖q u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),a,a,moving]
  rw [show (fun i j => K (A i) (A j)) = K from funext fun i => funext fun j => d i j]

#print axioms OsReflection.contraction
#print axioms OsReflection.same_norm
end OsReflection
