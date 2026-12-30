import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- Two charges on the axial current, symmetrized in one kind of index, give the stress tensor and
derivatives of the current. A trace term drops out. This is the form of upstream's `StressPair`.
[OA Algebra (17); MG Sector (3)] -/
def Stmt.StressPairs : Prop := ∀ T : Theory, Core T → ∀ α α' β β',
  (T.δ α (T.δb α' (T.bi T.R β β')) + T.δ α (T.δb β' (T.bi T.R β α')) =
    -(T.a : ℂ) • (T.biΘ β β' α α' + T.biΘ β α' α β') +
    (3 * T.a / 4 : ℂ) • (T.dd α α' (T.bi T.R β β') + T.dd α β' (T.bi T.R β α')) -
    (T.a / 4 : ℂ) • (T.dd β β' (T.bi T.R α α') + T.dd β α' (T.bi T.R α β'))) ∧
  T.δb α' (T.δ α (T.bi T.R β β')) + T.δb α' (T.δ β (T.bi T.R α β')) =
    (T.a : ℂ) • (T.biΘ β β' α α' + T.biΘ α β' β α') +
    (3 * T.a / 4 : ℂ) • (T.dd α α' (T.bi T.R β β') + T.dd β α' (T.bi T.R α β')) -
    (T.a / 4 : ℂ) • (T.dd β β' (T.bi T.R α α') + T.dd α β' (T.bi T.R β α'))

end GoT
