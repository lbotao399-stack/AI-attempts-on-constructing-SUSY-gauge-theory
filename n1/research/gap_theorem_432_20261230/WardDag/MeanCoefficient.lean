import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N8.** The average over directions exists as a bilinear map on all labels and is exactly covariant under all
complex rotations. On invariant labels it is the invariant part of the coefficient.
Depends: N6, `ScalarPart` (projections onto `dim n`), `UnitaryDense`. SYM: `expansion`
(`covariant`, `continuous`), `rot_poly`, `rot_dim`, `dim_finite`.
Source: MG Descent §2, line 146; OA Ring, proof of Theorem 2, lines 405-422. Row 9 (`MeanInsertion`). -/
def Ward.MeanCoefficient : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ) (S : T.ShortDistance n m),
  ∃ c M, S.IsMean c M ∧ (∀ s V W, M s V W ∈ T.dim S.order) ∧
  ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, (∀ g, T.rot g V = V ∧ T.rot g W = W) →
    ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ w : E4, ‖w‖ = 1 →
      S.cAt V W s w = c s V W ∧ S.dAt V W s w - M s V W ∈ T.nonscalar

end GoT
