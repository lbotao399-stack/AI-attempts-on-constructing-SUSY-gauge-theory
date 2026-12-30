import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N19.** An equivariant projection onto any finite-dimensional invariant space of labels that contains no
number, and it is zero on labels that act as numbers. So it descends to `Lab T`.
Depends: N18, `RotationCovariance` (proved; rotations keep static labels static). SYM: `rot_poly`, `rot_dim`, `dim_finite`, `dim_top`. Used by T8. -/
def Ward.LabelProjection : Prop := ∀ T : Theory, Core T → ∀ S : Submodule ℂ T.L, FiniteDimensional ℂ S →
  (∀ g, ∀ V ∈ S, T.rot g V ∈ S) → (∀ V ∈ S, T.Static V → V = 0) →
  ∃ p : Module.End ℂ T.L, (∀ g V, p (T.rot g V) = T.rot g (p V)) ∧ (∀ V, p V ∈ S) ∧ (∀ V ∈ S, p V = V) ∧
    ∀ V, T.Static V → p V = 0

end GoT
