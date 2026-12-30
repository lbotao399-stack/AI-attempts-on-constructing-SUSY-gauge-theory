import XuGap.GraphScale

/-!
# The skew generator for a Hermitian even smoothed contraction
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D}

def HermitianCore (A : Module.End ℂ D) : Prop :=
  ∀ x y : D, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ

end XuGap
