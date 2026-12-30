import GoT.Core
import WardDag.Pins

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3e.** The current multiplet on labels. Depends: `LabelAlgebra`, `AxialReal`, `StaticField`, `VacuumValue`,
`OppositeCurl`, N2. SYM: the multiplet clauses. Row 3. -/
def Ward.MultipletModel : Prop := ∀ T : Theory, Core T → ∀ (b : Base T)
  (Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)), FieldPins b Φ →
  ∃ F : XuGap.PointMultiplet Φ.susy (Lab T) RealTest,
    (∀ f p V z (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
      (F.smear f p (lab T V z) v : T.H) = ext T (part T p V, if p then 0 else z) f.1 u) ∧
    (∀ f (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
      ((F.fz f).scalar v : T.H) = T.field T.φb f.1 u) ∧
    (∃ c : ℝ, c ≠ 0 ∧
      ∀ i j, F.J i j = lab T ((c : ℂ) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.R β β') 0) ∧
    ∃ B ∈ T.dim 8, F.Bstar = lab T B 0 ∧
      (∀ (z : ℂ) (A : SL2), A.1 = !![z, 0; 0, z⁻¹] → ∀ D, T.rot (A, D) B = z ^ 4 • B) ∧
      ∀ (t : ℂ) (A : SL2), A.1 = !![1, t; 0, 1] → T.rot (A, 1) B = B

end GoT
