import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3a.** `SL2` reaches every rotation and every boost of the lower momentum. Pure algebra. Depends: nothing. -/
def Ward.LorentzCover : Prop :=
  (∀ R : XuGap.Spatial ≃ₗᵢ[ℝ] XuGap.Spatial, R.toLinearEquiv.det = 1 →
    ∃ A : SL2, ∀ p, lowMomentum (lorentz A p) = XuGap.spatialTurn R (lowMomentum p)) ∧
  ∀ n : XuGap.Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u →
    ∃ A : SL2, ∀ p, lowMomentum (lorentz A p) = XuGap.rapidityMap n u (lowMomentum p)

end GoT
