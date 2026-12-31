import TargetReconstruction.Statements.ChargeExtension
import TargetReconstruction.Root.AlgebraCore

/-! # The steps of the proof of `ChargeExtension`

`Algebra.Core T` is the span of the words applied to the vacuum, `Algebra.ev T` its inclusion in the Hilbert space, and `Algebra.phi T v f` a field as a map of this span. -/

namespace TargetReconstruction.Extension
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `E = 1 + P₃` on the domain. -/
def IsEnergy (T : Theory V) (E : T.domain →ₗ[ℂ] T.domain) : Prop := ∀ ψ, (E ψ : T.H) = ψ + T.momentum 3 ψ

/-- The charges as maps of the span of the words into itself. -/
structure CoreLaws (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H)
    (A Astar : Fin 2 → Algebra.Core T →ₗ[ℂ] Algebra.Core T) : Prop where
  agree : ∀ α x, Algebra.ev T (A α x) = Q α x.val ∧ Algebra.ev T (Astar α x) = Qstar α x.val
  vacuum : ∀ α (x : Algebra.Core T), Algebra.ev T x = T.vacuum → A α x = 0 ∧ Astar α x = 0
  adjoint : ∀ α x y, ⟪Algebra.ev T (Astar α x), Algebra.ev T y⟫_ℂ = ⟪Algebra.ev T x, Algebra.ev T (A α y)⟫_ℂ
  algebra : ∀ α β x y, ⟪Algebra.ev T (Astar α x), Algebra.ev T (Astar β y)⟫_ℂ + ⟪Algebra.ev T (A β x), Algebra.ev T (A α y)⟫_ℂ =
    2 * ∑ μ, sigma μ α β * ⟪Algebra.ev T x, T.momentum μ (Algebra.ev T y)⟫_ℂ
  algebra_zero : ∀ α β x y, ⟪Algebra.ev T (Astar α x), Algebra.ev T (A β y)⟫_ℂ + ⟪Algebra.ev T (Astar β x), Algebra.ev T (A α y)⟫_ℂ = 0
  variation : ∀ α v f x, A α (Algebra.phi T v f x) - Algebra.phi T (o.par v) f (A α x) = Algebra.phi T (δ α v) f x
  variation_star : ∀ α v f x, Astar α (Algebra.phi T v f x) - Algebra.phi T (o.par v) f (Astar α x) = Algebra.phi T (δstar α v) f x

/-- The charges on words. -/
def CoreNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H),
    Wightman o T → Regular T → T.Unique → WordCharges o T δ δstar Q Qstar →
    (∀ α β v (f : Test) (df : Fin 4 → Test), (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) → ∀ ψ : T.domain,
      T.field (δ α (δstar β v)) f ψ + T.field (δstar β (δ α v)) f ψ = (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (df μ) ψ) →
    (∀ α β v f (ψ : T.domain), T.field (δ α (δ β v)) f ψ + T.field (δ β (δ α v)) f ψ = 0) →
    ∃ A Astar, CoreLaws o T δ δstar Q Qstar A Astar

/-- The charges are bounded by one power of the energy more, for each power. -/
def BoundNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H)
    (A Astar : Fin 2 → Algebra.Core T →ₗ[ℂ] Algebra.Core T) (E : T.domain →ₗ[ℂ] T.domain),
    Wightman o T → Regular T → WordCharges o T δ δstar Q Qstar → CoreLaws o T δ δstar Q Qstar A Astar → IsEnergy T E →
    ∀ α (k : ℕ) x, ‖((E^k) (A α x).val : T.H)‖ ≤ 2 * ‖((E^(k+1)) x.val : T.H)‖ ∧ ‖((E^k) (Astar α x).val : T.H)‖ ≤ 2 * ‖((E^(k+1)) x.val : T.H)‖

/-- A map of the span of the words that is bounded in this way extends to the domain, with the same bounds. -/
def ExtendNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (E : T.domain →ₗ[ℂ] T.domain), Wightman o T → Regular T → IsEnergy T E →
    ∀ A : Algebra.Core T →ₗ[ℂ] Algebra.Core T, (∀ (k : ℕ) x, ‖((E^k) (A x).val : T.H)‖ ≤ 2 * ‖((E^(k+1)) x.val : T.H)‖) →
    ∃ A' : T.domain →ₗ[ℂ] T.domain, (∀ x, A' x.val = (A x).val) ∧ ∀ (k : ℕ) ψ, ‖((E^k) (A' ψ) : T.H)‖ ≤ 2 * ‖((E^(k+1)) ψ : T.H)‖

/-- The composition: all clauses of `ChargeLaws` pass from the words to the domain. -/
def ComposeNode : Prop := CoreNode → BoundNode → ExtendNode → ChargeExtension

end
end TargetReconstruction.Extension
