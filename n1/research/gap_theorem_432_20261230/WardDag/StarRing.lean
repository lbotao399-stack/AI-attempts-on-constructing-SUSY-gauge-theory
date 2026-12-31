import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N1.** The ring relation for `φb`, with the constant `v²`, `v ≠ 0` the vacuum value of `φb`.
Depends: `AdjointAlgebra`, `CondensateSquare`, `VacuumValue` (proved). SYM: `ring` with **R1**, `φ_star`, `condensate`.
Source: OA Ring, Theorem 2 (2), (3); MG Descent §2 after (5). Row 10, 14. The star part is compiled
(`ward_gap/StarExpansion.lean`, `star_ring`). -/
def Ward.StarRing : Prop := ∀ T : Theory, Core T → ∃ (S : T.ShortDistance 6 6) (v : ℂ),
  v ≠ 0 ∧ T.Condensate v ∧ T.RingBar S (v ^ 2)

end GoT
