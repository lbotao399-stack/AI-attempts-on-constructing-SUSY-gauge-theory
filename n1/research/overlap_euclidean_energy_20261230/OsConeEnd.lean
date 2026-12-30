import OsConeAction
import OsConeAngle
import OsConeReduction
import OsEnd
import OsFourEnd

/-!
# Every cone contains a total family of positive word classes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem cone : ConeClaim := by
  intro L R M S P U r c _
  letI := S.normed
  letI := S.inner
  letI := S.complete
  have m := cone_stable r c
  have j := cone_eventual r c
  refine ⟨?_,m,j⟩
  let K := coneSpace S c
  have b : Submodule.span ℂ (Set.range (vector S)) ≤ Kᗮᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    obtain ⟨n,e⟩ := j w
    exact backward_heat r.1.heat r.1.realTime.injective K (m 1) _ n
      (K.le_orthogonal_orthogonal e)
  rw [K.orthogonal_orthogonal_eq_closure] at b
  intro x
  have d : Dense ((Submodule.span ℂ (Set.range (vector S))) : Set S.H) :=
    total S.read S.dense
  exact closure_minimal b isClosed_closure (d x)

#print axioms OsReflection.cone
end OsReflection
