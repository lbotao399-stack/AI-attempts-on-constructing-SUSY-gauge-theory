import TargetReconstruction.Statements.Charges

/-!
# Nodes for `ChargeAlgebra`

The current gives only the trace of the anticommutator over the spinor index (`ChargeData.action`, `ChargeData.energy`). The trace is taken between vectors that are
moved by all of `SL(2,ℂ)`. `MomentumTurn` moves the momentum, `Polarize` recovers all components from the traces.
-/

namespace TargetReconstruction
open Complex Paper
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- A two by two matrix is zero if its trace is zero after each change of basis of determinant one. -/
def Polarize : Prop :=
  ∀ F : Fin 2 → Fin 2 → ℂ, (∀ A : SL2, ∑ α, ∑ a, ∑ b, (A⁻¹).val α a * conj ((A⁻¹).val α b) * F a b = 0) → ∀ a b, F a b = 0

/-- The matrix `σ^μ P_μ` between vectors that are moved by a Lorentz transformation. -/
def MomentumTurn : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T →
    ∀ (A : SL2) (ψ χ ψ' χ' : T.domain), T.poincare 0 A ψ = ψ' → T.poincare 0 A χ = χ' → ∀ α β : Fin 2,
      ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ =
        ∑ a, ∑ b, (A⁻¹).val α a * conj ((A⁻¹).val β b) * ∑ μ, sigma μ a b * ⟪(ψ':T.H), T.momentum μ χ'⟫_ℂ

end
end TargetReconstruction
