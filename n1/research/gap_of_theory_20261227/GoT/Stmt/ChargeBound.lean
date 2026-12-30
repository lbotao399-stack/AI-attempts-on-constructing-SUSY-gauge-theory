import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The charges commute with translations, keep the band `[0, E]`, and cost at most `√(2 a E)` on it.
[MG Uniform separation §1; OA Forward cone (30)] -/
def Stmt.ChargeBound : Prop := ∀ T : Theory, Core T → ∀ α,
  (∀ x v, T.Q α (T.U.move x v) = T.U.move x (T.Q α v) ∧
    T.Qb α (T.U.move x v) = T.U.move x (T.Qb α v)) ∧
  ∀ E, 0 ≤ E → ∀ v : T.U.smooth, (v : T.H) ∈ T.U.low E →
    (T.Q α v : T.H) ∈ T.U.low E ∧ (T.Qb α v : T.H) ∈ T.U.low E ∧
    ‖(T.Q α v : T.H)‖ ^ 2 ≤ 2 * T.a * E * ‖(v : T.H)‖ ^ 2 ∧
    ‖(T.Qb α v : T.H)‖ ^ 2 ≤ 2 * T.a * E * ‖(v : T.H)‖ ^ 2

end GoT
