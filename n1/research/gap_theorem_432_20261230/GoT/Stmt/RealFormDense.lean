import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- A polynomial in the entries of two unimodular matrices that vanishes on all pairs `(A, conj A)`
vanishes on all pairs. It extends Lorentz covariance to Euclidean rotations.
[OA Operators, Theorem 3, proof of (b)] -/
def Stmt.RealFormDense : Prop := ∀ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
  (∀ A A' : SL2, A'.1 = A.1.map conj → p.eval (entries A A') = 0) →
    ∀ A B : SL2, p.eval (entries A B) = 0

end GoT
