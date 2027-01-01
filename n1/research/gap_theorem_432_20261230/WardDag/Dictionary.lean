import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T4.** Upstream's operators on labels are ours up to fixed factors.
Depends: `LabelAlgebra` (proved); the definition of `Model`. Used by T8-T11. -/
def Ward.Dictionary : Prop := ∀ T : Theory, Core T → ∀ M : Model T, ∃ k k' : ℂ, k ≠ 0 ∧ k' ≠ 0 ∧
  (∀ V z, M.F.bar 1 (lab T V z) = lab T (k • T.δ 0 V) 0 ∧ M.F.bar 0 (lab T V z) = lab T (-k • T.δ 1 V) 0) ∧
  (∀ i j V z, M.F.deriv i j (lab T V z) = lab T (∑ β', ∑ β, (eps i β' * eps j β) •
    ∑ μ, (-I * tm μ β β') • T.der μ V) 0) ∧
  ∀ i j, (-1 / (2 * M.F.cX)) • M.F.bar 0 (M.F.J i j) =
    lab T (k' • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.abar β β') 0

end GoT
