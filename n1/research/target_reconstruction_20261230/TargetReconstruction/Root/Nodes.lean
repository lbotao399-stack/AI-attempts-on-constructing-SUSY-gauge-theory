import TargetReconstruction.Statements.Root

/-! # The four steps of the proof of `Root` -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `df μ` is the derivative of `f` in the direction `μ`. -/
def IsGradient (f : Test) (df : Fin 4 → Test) : Prop := ∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)

/-- `LabelLaws` as equations between the fields of one theory in real time. -/
structure FieldLaws (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) : Prop where
  antisymmetric : ∀ ρ σ α f, T.field (j (unit (.strength ρ σ α))) f = -T.field (j (unit (.strength σ ρ α))) f
  conserved : ∀ α f df, IsGradient f df → ∑ μ, T.field (j (current z y μ α)) (df μ) = 0
  upper : ∀ α f, T.field (δ α (j (unit (.bilinear true)))) f = w • T.field (j (varied α)) f
  lower : ∀ α f, T.field (δ α (j (unit (.bilinear false)))) f = 0
  algebra : ∀ α β v f df, IsGradient f df →
    T.field (δ α (δstar β v)) f + T.field (δstar β (δ α v)) f = (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (df μ)
  algebra_zero : ∀ α β v f, T.field (δ α (δ β v)) f + T.field (δ β (δ α v)) f = 0

/-- The lattice correlations along one sequence. -/
def LimitNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ), LatticeLimit G j c N a β Z →
    ∃ (N' : ℕ → ℕ+) (a' β' : ℕ → ℝ) (Z' : ℕ → Matrix Field Field ℂ), (∀ n, 0 < a' n) ∧ Tendsto a' atTop (𝓝 0) ∧
      Tendsto (fun n => (N' n : ℝ) * a' n) atTop atTop ∧ Tendsto β' atTop atTop ∧
      (∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z' n l m = 0) ∧
      ∀ k l f, TimeOrdered f → Tendsto (fun n => latticeCorrelation (N := N' n) (a' n) (β' n) c (Z' n) l f) atTop
        (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i))))

/-- The equations between labels hold for the fields of almost every sector. -/
def LawsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (T : Theory V) (hT : Wightman o T),
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) → Euclidean o G → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    TargetLabels o o' j → LabelLaws G j d δ δstar z y w →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, FieldLaws (F s) j δ δstar z y w

/-- The algebra of the charges on words. -/
def AlgebraNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (T : Theory V)
    (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H), Wightman o T → T.Unique → FieldLaws T j δ δstar z y w → Charges o T j δ δstar z y Q Qstar →
      (∀ α (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α Ω = 0 ∧ Qstar α Ω = 0) ∧
      (∀ α β, ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
        ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ = 2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
      ∀ α β, ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ, ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0

/-- One sector, restricted to the fields of the target. -/
def TargetNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V)
    (z y w : ℂ) (T : Theory V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H), w ≠ 0 → Wightman o T → T.Unique → TargetLabels o o' j →
    FieldLaws T j δ δstar z y w → Charges o T j δ δstar z y Q Qstar → LogarithmicTwoPoint (T.seen j) → WickDefect (T.seen j) →
    ∃ T' : QuantumTheory, IsWightman T' ∧ Interacting T' ∧ Nonempty (Supersymmetry T') ∧
      ∀ {k : ℕ} (l : Fin k → Field) x, T'.continued l x = T.continued (fun i => j (unit (l i))) x

/-- The composition. -/
def RootNode : Prop := LimitNode → LawsNode → TargetNode → Reconstruction → Sectors → Root

end
end TargetReconstruction
