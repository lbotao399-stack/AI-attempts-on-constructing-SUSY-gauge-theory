import TargetUniformOrder.Outer

/-! One joint family of intermediate limits for all labels, arities and tests. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

theorem Scalar.converges (h : Scalar G j c N a β Z) : Converges G j c N a β Z := by
  have hall : ∀ k (l : Fin k → Paper.Field) (f : TestSpace (Sites k)),
      ∃ S : ℕ → ℂ, TimeOrdered f →
        (∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l m n f)
          atTop (𝓝 (S m))) ∧ Tendsto S atTop
            (𝓝 (∫ y : Sites k, f y * (∏ i, timeFactor (l i)) *
              G k y fun i => j (TargetReconstruction.unit (l i)))) := by
    intro k l f
    by_cases hf : TimeOrdered f
    · obtain ⟨S,hS⟩ := h.single l f hf
      exact ⟨S,fun _ => hS⟩
    · exact ⟨0,fun ht => (hf ht).elim⟩
  choose S hS using hall
  exact ⟨fun m k l f => S k l f m,fun k l f hf => (hS k l f hf).1,
    fun k l f hf => (hS k l f hf).2⟩

theorem scalar_limit (P : Path c N a β Z) (h : Scalar G j c N a β Z) :
    LatticeLimit G j c N a β Z :=
  weighted_limit ⟨P.cutoff,P.positive,P.spacing,P.coupling,P.period,P.blocks,h.converges⟩
    (weighted_of_polynomial h.polynomial)

end
end TargetReconstruction.UniformOrder
