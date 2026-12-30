import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The commutator of energy or momentum with a smeared field is the field of the derivative.
[infinitesimal form of OA Operators, Theorem 2; signs as in MG Sector (7)] -/
def Stmt.FieldTranslation : Prop := ∀ T : Theory, Core T → ∀ ν V (h : Test),
  T.U.P ν * T.field V h - T.field V h * T.U.P ν =
    (if ν = 0 then -1 else I : ℂ) • T.field (T.der ν V) h

end GoT
