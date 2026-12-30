import OsPowers
import OsVelocity
import OsRegularTotal
import OsAverageDerivative

/-!
# Strongly continuous one-parameter groups have a dense invariant smooth domain and a symmetric generator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem generator : GeneratorClaim := by
  intro H _ _ _ V p
  refine ⟨infinitesimal p,regular_total p,infinitesimal_symmetric p,
    infinitesimal_derivative p,?_⟩
  intro f b d v
  have e := average_regular p b d v
  refine ⟨e,?_⟩
  have q : velocity V ⟨average V f v,e⟩ = -(average V (deriv f) v) :=
    (derivative_at_zero p (b.of_le (by simp)) d v).deriv
  rw [infinitesimal_value,q,neg_smul,smul_neg,neg_neg]

theorem flow_generator : FlowClaim := by
  intro G _ _ k p H _ _ _ W c
  exact ⟨line p W c,generator (line p W c)⟩

#print axioms OsReflection.generator
#print axioms OsReflection.flow_generator
end OsReflection
