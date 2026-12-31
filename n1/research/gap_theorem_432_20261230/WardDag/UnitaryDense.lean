import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N18.** Unitary pairs are Zariski dense. Companion of `RealFormDense`, which is about `(A, conj A)`.
Depends: nothing. Used by N8, N13, N17. -/
def Ward.UnitaryDense : Prop := ∀ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
  (∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → p.eval (entries A B) = 0) →
    ∀ A B : SL2, p.eval (entries A B) = 0

end GoT
