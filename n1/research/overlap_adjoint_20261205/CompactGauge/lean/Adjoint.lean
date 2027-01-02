import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Form adjoints on the common smooth core, followed by heat regularization.
The values of T and S outside the core are never used. -/

namespace CompactGauge

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equality of the closed partner graph with the adjoint relation and
uniqueness of the adjoint value. No hypothesis about a gap at zero. -/
theorem heat_adjoint (D : Set E) (T S : E → E) (h : ℕ → E → E)
    (regular : ∀ n x, h n x ∈ D)
    (symmetric : ∀ n x y, ⟪h n x,y⟫_ℝ = ⟪x,h n y⟫_ℝ)
    (approximation : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 x))
    (commute : ∀ n x, x ∈ D → T (h n x) = h n (T x))
    (form : ∀ x, x ∈ D → ∀ y, y ∈ D → ⟪T x,y⟫_ℝ = ⟪x,S y⟫_ℝ) :
    closure {p : E × E | p.1 ∈ D ∧ S p.1 = p.2} =
        {p : E × E | ∀ x, x ∈ D → ⟪T x,p.1⟫_ℝ = ⟪x,p.2⟫_ℝ} ∧
    (∀ u v w : E, (∀ x, x ∈ D → ⟪T x,u⟫_ℝ = ⟪x,v⟫_ℝ) →
      (∀ x, x ∈ D → ⟪T x,u⟫_ℝ = ⟪x,w⟫_ℝ) → v = w) := by
  have unique (v w : E) (heq : ∀ x, x ∈ D → ⟪x,v⟫_ℝ = ⟪x,w⟫_ℝ) : v = w := by
    have hall (x : E) : ⟪x,v⟫_ℝ = ⟪x,w⟫_ℝ := by
      exact tendsto_nhds_unique_of_eventuallyEq
        ((approximation x).inner tendsto_const_nhds)
        ((approximation x).inner tendsto_const_nhds)
        (Eventually.of_forall fun n => heq _ (regular n x))
    have hz := hall (v-w)
    rw [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro p hp x hx
    have hc : IsClosed {z : E × E | ⟪T x,z.1⟫_ℝ = ⟪x,z.2⟫_ℝ} :=
      isClosed_eq (continuous_const.inner continuous_fst)
        (continuous_const.inner continuous_snd)
    apply closure_minimal _ hc hp
    intro z hz
    exact (form x hx z.1 hz.1).trans (congrArg (fun y : E => ⟪x,y⟫_ℝ) hz.2)
  · intro p hp
    have heq (n : ℕ) : S (h n p.1) = h n p.2 := by
      apply unique
      intro x hx
      rw [← form x hx _ (regular n p.1), ← symmetric, ← commute n x hx,
        hp _ (regular n x), symmetric]
    have ht : Tendsto (fun n => (h n p.1, h n p.2)) atTop (𝓝 p) :=
      (approximation p.1).prodMk_nhds (approximation p.2)
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨regular n _, heq n⟩)
  · intro u v w hv hw
    exact unique v w fun x hx => (hv x hx).symm.trans (hw x hx)

end CompactGauge
