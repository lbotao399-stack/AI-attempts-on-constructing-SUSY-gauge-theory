import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- Derivatives and both charges are spinors under all rotations of labels.
[OA Symmetry, Theorem 2; used in MG Descent §2] -/
def Stmt.RotationCovariance : Prop := ∀ T : Theory, Core T → ∀ (A B : SL2) V,
  (∀ α α', T.rot (A, B) (T.dd α α' V) =
    ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') • T.dd β β' (T.rot (A, B) V)) ∧
  (∀ α, T.rot (A, B) (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V)) ∧
  ∀ α, T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V)

end GoT
