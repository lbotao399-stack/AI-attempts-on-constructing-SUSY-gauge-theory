import XuGap.GraphClosure

/-!
# The bicommutant of affiliated field closures on the common core
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {t u : ℝ}
    {R U : H →L[ℂ] H}

variable [CompleteSpace H]

/-- Bounded local operators are in the bicommutant of the generating
closed fields. Both R and its adjoint must leave the closed graphs invariant. -/
def GeneratedByFields (fields : Set (Module.End ℂ D)) (U : H →L[ℂ] H) : Prop :=
  ∀ R : H →L[ℂ] H,
    (∀ F ∈ fields, PreservesGraph R F ∧ PreservesGraph (ContinuousLinearMap.adjoint R) F) →
      Commute R U

def LocalCore (fields : Set (Module.End ℂ D)) (A : Module.End ℂ D) : Prop :=
  ∃ U : H →L[ℂ] H, GeneratedByFields fields U ∧ ∀ x : D, U x = A x

end XuGap
