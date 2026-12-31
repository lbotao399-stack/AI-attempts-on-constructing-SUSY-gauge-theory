import GoT.Core
import WardDag.Model
import XuGap.AngularColumn

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T10.** The Ward identities of the product along all spatial directions, with one table of harmonics and one
column for all of them.
Depends: N6, N7, N10, N11, N12, N13, N14, T4, T8, `PairDictionary`; `RotationCovariance` (proved). N12 and N13 are for
`u = e₀`; the rotation `(Fr.B.rest hu).rot` carries them to all `u` (`S.covariant`, `X.mean.rotate`). Rows 12, 13. -/
def Ward.SheetExists : Prop := ∀ T : Theory, Core T → ∀ (M : Model T) (Fr : Frame M) (h : Fr.R.Weights) (Hk : Hook M)
  (w : Words Fr Hk), ∃ (d₁ d₂ : ℕ)
  (Δ : XuGap.AngularExpansion XuGap.UnitSphere₃ (EuclideanSpace ℂ (Fin d₁)) (EuclideanSpace ℂ (Fin d₂)))
  (K : XuGap.AngularColumn (probes (Lab T)) (EuclideanSpace ℂ (Fin d₂))),
  ∀ x₀ : XuGap.UnitSphere₃, x₀.val 0 = 0 → ∀ u, ∀ hu : XuGap.spinRay u 0 = 1, ⟪x₀.val, XuGap.spinRay u⟫_ℝ = 0 →
    Nonempty (XuGap.AngularSheet w.X h Δ x₀ K (Fr.B.rest hu))

end GoT
