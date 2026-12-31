import TargetReconstruction.Statements.WardInputs

/-! # The steps of the proof of `SectorWard` and `InputsFromWard` -/

namespace TargetReconstruction.Ward
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The vacuum expectation of each varied word is zero. -/
def Vanishes (o : Ops V) (T : Theory V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ w (Ω : T.domain), (Ω:T.H) = T.vacuum → ⟪T.vacuum, T.vary o D w Ω⟫_ℂ = 0

/-- The variations are covariant as fields. -/
def Rotates (o : Ops V) (T : Theory V) (δ : Fin 2 → V →ₗ[ℂ] V) : Prop :=
  ∀ A B, IsConj A B → ∀ α v f, T.field (o.rot (A,B) (δ α v)) f = ∑ β, (A⁻¹).val α β • T.field (δ β (o.rot (A,B) v)) f

/-- Vectors that are invariant under translations are invariant under the Lorentz group. -/
def InvariantNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T →
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) → ∀ ψ : T.H, (∀ a, T.poincare a 1 ψ = ψ) → ∀ A, T.poincare 0 A ψ = ψ

/-- The mean over all translations: the projection `P` on the invariant vectors, and an identity between two matrix elements passes to `P`. -/
def MeanNode : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : Space → H ≃ₗᵢ[ℂ] H),
    U 0 = .refl ℂ H → (∀ a b, U (a + b) = (U b).trans (U a)) → (∀ ψ, Continuous fun a => U a ψ) →
    ∃ P : H →L[ℂ] H, (∀ v a, U a (P v) = P v) ∧ (∀ v, (∀ a, U a v = v) → P v = v) ∧ (∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ) ∧
      ∀ x y x' y', (∀ a, ⟪x, U a y⟫_ℂ = ⟪x', U a y'⟫_ℂ) → ⟪x, P y⟫_ℂ = ⟪x', P y'⟫_ℂ

/-- In the theory of the average the varied words are orthogonal to all invariant vectors. -/
def OrthogonalNode : Prop :=
  MeanNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T →
    (∀ ψ : T.H, (∀ a, T.poincare a 1 ψ = ψ) → ∀ A, T.poincare 0 A ψ = ψ) →
    ∀ δ : Fin 2 → V →ₗ[ℂ] V, (∀ α, Vanishes o T (δ α)) → Rotates o T δ →
      ∀ α w (Ω : T.domain), (Ω:T.H) = T.vacuum → ∀ Ω' : T.H, (∀ a, T.poincare a 1 Ω' = Ω') → ⟪Ω', T.vary o (δ α) w Ω⟫_ℂ = 0

/-- The expectation of the varied words vanishes in almost every sector, with one null set for all words. -/
def VanishNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T), (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F → ∀ D : V →ₗ[ℂ] V,
      (∀ w (Ω : T.domain), (Ω:T.H) = T.vacuum → ∀ Ω' : T.H, (∀ a, T.poincare a 1 Ω' = Ω') → ⟪Ω', T.vary o D w Ω⟫_ℂ = 0) →
      ∀ᵐ s ∂P, Vanishes o (F s) D

/-- The variation for the adjoint charge is adjoint to the variation, on words. -/
def AdjointNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → ∀ D : V →ₗ[ℂ] V, Vanishes o T D →
    ∀ u w (Ω : T.domain), (Ω:T.H) = T.vacuum → ⟪(T.vary o (o.adjointVariation D) u Ω : T.H), T.word w Ω⟫_ℂ = ⟪(T.word u Ω : T.H), T.vary o D w Ω⟫_ℂ

/-- The charges of one theory. -/
def OperatorNode : Prop :=
  AdjointNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T →
    ∀ δ : Fin 2 → V →ₗ[ℂ] V, (∀ α, Vanishes o T (δ α)) → Rotates o T δ →
      ∃ Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H, WordCharges o T δ (fun α => o.adjointVariation (δ α)) Q Qstar ∧
        ∀ α w (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α (T.word w Ω) = T.vary o (δ α) w Ω ∧ Qstar α (T.word w Ω) = T.vary o (o.adjointVariation (δ α)) w Ω

/-- The Ward identity passes from Euclidean points to the vacuum expectations of words in real time. -/
def RealWardNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Theory V), Wightman o T → Continues T G → ∀ D : V →ₗ[ℂ] V,
    (∀ k (u : Fin k → V) y, Function.Injective y → ∑ i, G k y (fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n) = 0) →
    Vanishes o T D

/-- The covariance passes from unitary matrices to the Lorentz group. -/
def RealRotationNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Theory V), Wightman o T → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ δ : Fin 2 → V →ₗ[ℂ] V, WardLaws o G δ → Rotates o T δ

end
end TargetReconstruction.Ward
