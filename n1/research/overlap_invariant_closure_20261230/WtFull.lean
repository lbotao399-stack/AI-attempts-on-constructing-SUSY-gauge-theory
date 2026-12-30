import WtFullClaim
import WtClosed

/-!
# The ambient weak commutant is a weakly closed unital abelian star algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


theorem full : FullClaim := by
  intro T s a
  refine ⟨?_,?_,fun _ h => star_test s h,?_,?_⟩
  · intro V f g _ r v _ w _
    exact s.field_star V f g r v w
  · intro B
    refine ⟨?_,pair_limit B⟩
    intro h n v w ε hε
    exact ⟨B,h,fun i => by simpa only [sub_self,norm_zero] using hε⟩
  · intro B h c V f g p r v hv w hw
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
      inner_smul_right,h V f g p r v hv w hw]
  · intro B C h k
    refine ⟨?_,product s h k,abelian s a B C h k⟩
    intro V f g p r v hv w hw
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,inner_add_right,
      h V f g p r v hv w hw,k V f g p r v hv w hw]

#print axioms InvariantClosure.full
end InvariantClosure
