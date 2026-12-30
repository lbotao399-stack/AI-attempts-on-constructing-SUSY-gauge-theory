import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N17.** Equivariant projections by compact averaging: onto the invariant labels, and onto each `dim n`.
Depends: `UnitaryDense`. SYM: `rot_poly`, `rot_dim`, `dim_finite`, `dim_top`. Used by N8, N9. -/
def Ward.ScalarPart : Prop := ∀ T : Theory, Core T →
  (∃ p : Module.End ℂ T.L, (∀ g V, p (T.rot g V) = p V) ∧ (∀ g V, T.rot g (p V) = p V) ∧
    (∀ V, (∀ g, T.rot g V = V) → p V = V) ∧ ∀ n, ∀ V ∈ T.dim n, p V ∈ T.dim n) ∧
  ∀ n, ∃ p : Module.End ℂ T.L, (∀ g V, p (T.rot g V) = T.rot g (p V)) ∧ (∀ V, p V ∈ T.dim n) ∧
    ∀ V ∈ T.dim n, p V = V

end GoT
