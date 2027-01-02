import ActualOldNativeRatioMayerFiniteHit432
/-! Exact full endpoint multiplicity accounting. Linear label has one
numbered endpoint, quadratic two even if same coordinate. Hence the
same Gaussian trace hit mass ≤2 times actual selected label sum. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {G I:Type}[Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioEndpointCountTotal432(l:RatioLabel G I):
    (∑i:I,((ratioEndpoints l).count i:ℝ))=(ratioEndpoints l).length:=by
  cases l with
  | linear j=>simp [ratioEndpoints,List.count_cons]
  | quadratic j k x p=>
    simp only [ratioEndpoints,List.count_cons,List.count_nil,Nat.zero_add,List.length_cons,List.length_nil]
    push_cast
    simp_rw [Finset.sum_add_distrib]
    norm_num

theorem actualOldNativeRatioEndpointHitTotal432(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)
    (hb:∀l∈F,0≤b l):
    (∑i:I,actualOldNativeRatioEndpointHit432 F b i)≤2*(∑l∈F,b l):=by
  unfold actualOldNativeRatioEndpointHit432
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,actualOldNativeRatioEndpointCountTotal432]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have h:(ratioEndpoints l).length≤2:=by cases l <;> simp [ratioEndpoints]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hb l hl)).trans_eq (mul_comm _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointCountTotal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointHitTotal432
