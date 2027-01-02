import RatioGas.Forest

/-! Exhaust all finite selections in an arbitrary label type. Removing the empty family at a prescribed site keeps the small one-site price. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [DecidableEq I]
variable {a R : ℝ} (ha : 0 ≤ a)
  (site : ∀ z (K : Finset I), (∀ i ∈ K, z ∈ A i) →
    ∑ i ∈ K, p i * Real.exp (a*(A i).card) ≤ R)
  (small : 1+R ≤ Real.exp a)

omit [DecidableEq I] [DecidableEq T] in
include hp ha site small in
theorem complete : Summable (bill A S p) ∧ (∑' v, bill A S p v) ≤ Real.exp (a*S.card) := by
  have b (t : Finset (Finset I)) : (∑ v ∈ t, bill A S p v) ≤ Real.exp (a*S.card) := by
    have sub : t ⊆ (t.biUnion id).powerset :=
      fun v hv => Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hv)
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ => nonneg A S p hp v).trans
      (bound A S p hp ha site small _)
  have s := summable_of_sum_le (nonneg A S p hp) b
  exact ⟨s,s.tsum_le_of_sum_le b⟩

def rooted (v : Finset I) := if v.Nonempty then bill A {z} p v else 0

omit [DecidableEq I] [DecidableEq T] in
include hp in
theorem root_nn (v : Finset I) : 0 ≤ rooted A z p v := by
  unfold rooted
  split
  · exact nonneg A _ p hp v
  exact le_rfl

omit [DecidableEq I] [DecidableEq T] in
include hp ha site small in
theorem nonempty : Summable (rooted A z p) ∧ (∑' v, rooted A z p v) ≤ R := by
  have b (t : Finset (Finset I)) : (∑ v ∈ t, rooted A z p v) ≤ R := by
    let K := t.biUnion id
    have sub : t ⊆ K.powerset :=
      fun v hv => Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hv)
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ => root_nn A z p hp v).trans ?_
    have e : (∑ v ∈ K.powerset, rooted A z p v) + 1 = forest A {z} p K := by
      rw [← show (∑ v ∈ K.powerset, if v = ∅ then (1:ℝ) else 0) = 1 by simp,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases v.eq_empty_or_nonempty with rfl|h
      · simp [rooted,bill,attached]
      rw [rooted,if_pos h,if_neg h.ne_empty,add_zero]
    linarith only [e,point A z p hp ha site small K]
  have s := summable_of_sum_le (root_nn A z p hp) b
  exact ⟨s,s.tsum_le_of_sum_le b⟩

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.complete
#print axioms XuGap.RatioGas.rooted
#print axioms XuGap.RatioGas.root_nn
#print axioms XuGap.RatioGas.nonempty
