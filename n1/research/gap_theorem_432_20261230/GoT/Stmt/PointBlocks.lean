import GoT.Lib.Block

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- The point field between bands is a bounded operator, with all its formal properties. -/
def Stmt.PointBlocks : Prop := ∀ T : Theory, Core T →
  (∀ V E, 0 ≤ E → T.IsBlock E V (T.block E V) ∧ ∀ X, T.IsBlock E V X → X = T.block E V) ∧
  (∀ E, 0 ≤ E → ∀ (c : ℂ) V W, T.block E (c • V + W) = c • T.block E V + T.block E W) ∧
  (∀ V x y, 0 ≤ x → x ≤ y →
    T.block x V = (T.U.cut x).comp ((T.block y V).comp (T.U.cut x))) ∧
  (∀ V E, 0 ≤ E → T.block E (T.star V) = ContinuousLinearMap.adjoint (T.block E V)) ∧
  (∀ V, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ E, 0 ≤ E → ‖T.block E V‖ ≤ C * (1 + E) ^ N) ∧
  ∀ V E, 0 ≤ E → ∀ μ, HasLineDerivAt ℝ
    (fun x : E4 => (T.U.tr x).comp ((T.block E V).comp (T.U.tr (-x))))
    ((if μ = 0 then -I else 1 : ℂ) • T.block E (T.der μ V)) 0 (EuclideanSpace.single μ 1)

end GoT
