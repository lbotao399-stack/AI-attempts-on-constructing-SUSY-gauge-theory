import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N11, (A1).** `Q_1 U_μ = ∂_μ (φb φb)` for the averaged coefficients, up to a power of `s`. Its exact form for test
functions follows by the compiled `ExactTests.mean`.
Depends: N5, N10 (of the average only `IsMean.mean` is used). SYM: through them.
Source: MG Descent (3). Row 13 (`MeanWard`). -/
def Ward.MeanWardLimit : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ) (S : T.ShortDistance n m) c M,
  10 ≤ n → 10 ≤ m → S.IsMean c M → ∀ μ,
  T.Small (fun _ _ => 0) fun s _ =>
    T.δ 0 (M s (T.abar μ) T.φb + M s T.φb (T.abar μ)) - T.der μ (M s T.φb T.φb)

end GoT
