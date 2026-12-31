import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- The one-form `a` descends from `∂φ`, its highest component is `desc`, and its curl is
`Q̄_-`-exact in all components, with a covariant antisymmetric primitive. [MG Descent (2)] -/
def Stmt.DescentForm : Prop := ∀ T : Theory, Core T →
  (∀ β, T.aform β 1 = T.desc β) ∧
  (∀ β β', T.δb 0 (T.aform β β') = T.dd β β' T.φ) ∧
  ∃ b : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T.L, (∀ α α' β β', b α α' β β' ∈ T.dim 8) ∧
    (∀ α α' β β', T.dd α α' (T.aform β β') - T.dd β β' (T.aform α α') = T.δb 0 (b α α' β β')) ∧
    (∀ α α' β β', b β β' α α' = -b α α' β β') ∧
    ∀ (z : ℂ) (A D : SL2), D.1 = !![z, 0; 0, z⁻¹] → ∀ α α' β β',
      T.rot (A, D) (b α α' β β') = ∑ γ, ∑ δ,
        (z ^ 2 * (D⁻¹).1 α' α' * (D⁻¹).1 β' β' * (A⁻¹).1 α γ * (A⁻¹).1 β δ) • b γ α' δ β'

end GoT
