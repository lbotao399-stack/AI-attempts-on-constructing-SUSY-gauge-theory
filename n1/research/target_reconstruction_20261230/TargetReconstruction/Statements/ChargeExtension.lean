import TargetReconstruction.Statements.Root

/-!
# Charges on all smooth vectors: statement

Step 28 gives the charges on words applied to the vacuum. `ChargeExtension` extends them to all smooth vectors, with the clauses of `ChargeLaws`. This takes the
place of `ChargeAlgebra`, whose hypothesis `ChargeData.charge` is for all smooth vectors and does not hold for the theory of the notes. No integral of a current occurs here.

Why it holds: the charges annihilate the vacuum, so by the variations they map words to sums of words. On the span of the words the algebra gives
`∑ α, (‖Q α ψ‖² + ‖Qstar α ψ‖²) = 4 ⟪ψ, P₃ ψ⟫`, and the charges commute with `E = 1 + P₃`. So they are bounded in the norms `‖E^n ·‖`, in which the words are dense by `Regular`.

This file has definitions only.
-/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The clauses `adjoint`, `variation`, `variation_star`, `covariant` of `Charges`: they speak of words applied to the vacuum, with any labels. The values of `Q` and `Qstar`
on other vectors are not restricted. -/
structure WordCharges (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) : Prop where
  adjoint : ∀ α, ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ, ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ
  variation : ∀ α v (f g : Test), (∀ x, g x = conj (f x)) → ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
    ⟪(ψ:T.H), Q α (T.field v f χ)⟫_ℂ - ⟪(T.field (o.star (o.par v)) g ψ : T.H), Q α χ⟫_ℂ = ⟪(ψ:T.H), T.field (δ α v) f χ⟫_ℂ
  variation_star : ∀ α v (f g : Test), (∀ x, g x = conj (f x)) → ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
    ⟪(ψ:T.H), Qstar α (T.field v f χ)⟫_ℂ - ⟪(T.field (o.star (o.par v)) g ψ : T.H), Qstar α χ⟫_ℂ = ⟪(ψ:T.H), T.field (δstar α v) f χ⟫_ℂ
  covariant : ∀ a A α, ∀ ψ ∈ T.words Set.univ, ∀ χ : T.domain, T.poincare a A ψ = χ → T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ

/-- **Charges on all smooth vectors** (Steps 28 and 30 (b), for a theory with one vacuum).

Hypotheses: `Wightman` and `Regular` for a sector from `Sectors`; `WordCharges` from Step 28 and the covariance of Step 29 (they are clauses of `Charges`); the two equations between
fields from the algebra of the variations of labels, Steps 23 (a) and 27 (a), where `df μ` is the derivative of `f` in the direction `μ`. The conclusion has the clauses
`vacuum`, `adjoint`, `algebra`, `algebra_zero` and `covariant` of `Paper.Supersymmetry` for the extended charges, and the variations of all fields. -/
def ChargeExtension : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H),
    Wightman o T → Regular T → T.Unique → WordCharges o T δ δstar Q Qstar →
    (∀ α β v (f : Test) (df : Fin 4 → Test), (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) → ∀ ψ : T.domain,
      T.field (δ α (δstar β v)) f ψ + T.field (δstar β (δ α v)) f ψ = (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (df μ) ψ) →
    (∀ α β v f (ψ : T.domain), T.field (δ α (δ β v)) f ψ + T.field (δ β (δ α v)) f ψ = 0) →
    ∃ Q' Qstar' : Fin 2 → T.domain →ₗ[ℂ] T.domain, ChargeLaws o T δ δstar Q' Qstar' ∧
      (∀ α, ∀ ψ ∈ T.words Set.univ, (Q' α ψ : T.H) = Q α ψ ∧ (Qstar' α ψ : T.H) = Qstar α ψ) ∧
      ∀ α (Ω : T.domain), (Ω:T.H) = T.vacuum → Q' α Ω = 0 ∧ Qstar' α Ω = 0

end
end TargetReconstruction
