import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N9.** The averaged product `φb φb` is `v² + Q_1 Y_s` up to a power of `s`, for every expansion and every
average of it. After upstream's finite part this is the exact relation of `ChiralProduct`.
Depends: N1, N5, N8, `ScalarPart` (an invariant label in `nonscalar` is zero). SYM: through them.
Source: OA Ring, Theorem 2; MG Descent (5). Row 10 (`ChiralProduct.relation`, `.nonzero`). -/
def Ward.MeanRing : Prop := ∀ T : Theory, Core T → ∀ v : ℂ, T.Condensate v → v ≠ 0 ∧
  ∀ (n m : ℕ) (S : T.ShortDistance n m) c M, 10 ≤ n → 10 ≤ m → S.IsMean c M → ∃ Y : ℝ → T.L,
    (∀ s, Y s ∈ T.dim 11 ∧ T.RightScalar 1 (Y s)) ∧
    T.Small (fun s _ => c s T.φb T.φb - v ^ 2) fun s _ => M s T.φb T.φb - T.δ 0 (Y s)

end GoT
