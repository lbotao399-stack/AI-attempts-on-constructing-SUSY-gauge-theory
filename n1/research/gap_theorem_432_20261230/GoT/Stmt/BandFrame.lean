import GoT.Lib.Block
import XuGap.TensorGap

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- Energy on a band, its kernel, and translations of a band extended by one. -/
def Stmt.BandFrame : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → ∀ E, 0 ≤ E →
      (∀ v, (∀ x, U.trans x v = v) → v ∈ U.low E) ∧
      (∃ A, U.IsHP E A) ∧
      (∀ A, U.IsHP E A → ∀ v, A v = 0 → ∀ x, U.trans x (U.cut E v) = U.cut E v) ∧
      (∀ x, (U.tr x).comp (U.cut E) = (U.cut E).comp (U.tr x)) ∧
      ∃ L : XuGap.Translations H, ∀ x : E4,
        L.L (XuGap.coordinates x) = (U.tr x).comp (U.cut E) + (1 - U.cut E) ∧
        L.R (XuGap.coordinates x) = (U.tr (-x)).comp (U.cut E) + (1 - U.cut E)

end GoT
