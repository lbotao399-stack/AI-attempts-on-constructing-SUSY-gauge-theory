import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T8.** The averaged product `φb φb` in upstream's types, with the exact ring relation of its finite part.
Depends: N1, N8, N9, N10, T4, `LabelProjection`; `StaticField`, `VacuumValue` (proved). The average descends to the quotient
of labels only after the projection onto the span of `φb` and all `δ_α R_μ`. SYM: `condensate`, `φ_scalar`, `φ_star`,
`Fb_ne`, `variation`, `field_injective`, `R_vector`, `δ_dim`, `expansion`. Rows 9, 10, 14. -/
def Ward.ProductExists : Prop := ∀ T : Theory, Core T → ∀ (M : Model T) (Fr : Frame M) (Hk : Hook M),
  Nonempty (Words Fr Hk)

end GoT
