import ActualOldNativeRatioMayerFiniteHit432
import ActualOldNativeRatioComplexAllVertexMass432
/-! True original endpoint multiplicity is bounded by the original
full ordered physical read multiplicity. Extra intermediate vertices
may repeat but are NEVER dropped from source support. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioEndpointRootHit432(loc:I↪G)(i:I)(l:RatioLabel G I):
    (ratioEndpoints l).count i≤(ratioFullReads loc l).count (loc i):=by
  cases l with
  | linear k=>
    by_cases h:k=i <;> simp [ratioEndpoints,ratioFullReads,h,loc.injective.eq_iff]
  | quadratic a b x p=>
    by_cases ha:a=i <;> by_cases hb:b=i <;>
      simp [ratioEndpoints,ratioFullReads,List.count_cons,List.count_append,ha,hb,loc.injective.eq_iff] <;> omega

theorem actualOldNativeRatioEndpointHitFullRead432(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)
    (hb:∀l∈F,0≤b l)(loc:I↪G)(i:I):
    actualOldNativeRatioEndpointHit432 F b i≤∑l∈F,b l*((ratioFullReads loc l).count (loc i):ℝ):=by
  unfold actualOldNativeRatioEndpointHit432
  apply Finset.sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast actualOldNativeRatioEndpointRootHit432 loc i l) (hb l hl)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointRootHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointHitFullRead432
