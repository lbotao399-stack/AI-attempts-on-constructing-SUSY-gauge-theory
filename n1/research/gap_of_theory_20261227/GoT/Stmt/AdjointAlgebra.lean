import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The adjoint of labels is an involution, exchanges the two charges, and reverses the bispinor
index of a derivative. [OA Operators §6; MG Sector §1] -/
def Stmt.AdjointAlgebra : Prop := ∀ T : Theory, Core T →
  (∀ V, T.star (T.star V) = V) ∧
  (∀ μ V, T.star (T.der μ V) = (if μ = 0 then -1 else 1 : ℂ) • T.der μ (T.star V)) ∧
  (∀ α α' V, T.star (T.dd α α' V) = -T.dd α' α (T.star V)) ∧
  (∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)) ∧
    T.star (T.δb α V) = T.δ α (T.star (T.par V))) ∧
  ∀ (A B A' B' : SL2) V, A'.1 = A.1.map conj → B'.1 = B.1.map conj →
    T.star (T.rot (A, B) V) = T.rot (B', A') (T.star V)

end GoT
