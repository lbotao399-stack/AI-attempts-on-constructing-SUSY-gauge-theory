import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
open scoped BigOperators
variable {edge Tr:Type*}[DecidableEq edge]
/-- In one canonical ordered breadth-first tree class, extra eligible
actual intersection edges form the Boolean interval. Its entire
alternating sum is a single sign or zero. The source proof constructs
the interval from the literal hard-core intersection graph. -/
theorem originalShortTreeInterval851 (T U:Finset edge)(h:Disjoint T U):
    (∑ X∈U.powerset,(-1:ℤ)^(T∪X).card)=
      (-1:ℤ)^T.card*(if U=∅ then 1 else 0):=by
  calc
    _=∑ X∈U.powerset,(-1:ℤ)^T.card*(-1:ℤ)^X.card:=by
      apply Finset.sum_congr rfl
      intro X hX
      rw [Finset.card_union_of_disjoint (h.mono_right (Finset.mem_powerset.mp hX)),pow_add]
    _=_:=by rw [←Finset.mul_sum,Finset.sum_powerset_neg_one_pow_card]
/-- Exact tree-class alternating graph estimate, with no independent
edge probability. Apply to the canonical classes of the same actual
selected support-intersection graph before integrating sources. -/
theorem originalShortIntersectionTreeBound851 (trees:Finset Tr)
    (T U:Tr→Finset edge)(h:∀ t∈trees,Disjoint (T t) (U t)):
    |∑ t∈trees,∑ X∈(U t).powerset,(-1:ℤ)^(T t∪X).card|≤(trees.card:ℤ):=by
  calc
    _≤∑ t∈trees,|∑ X∈(U t).powerset,(-1:ℤ)^(T t∪X).card|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _t∈trees,(1:ℤ):=by
      apply Finset.sum_le_sum
      intro t ht
      rw [originalShortTreeInterval851 _ _ (h t ht)]
      by_cases he:U t=∅ <;> simp [he,abs_pow]
    _=_:=by simp
#print axioms originalShortTreeInterval851
#print axioms originalShortIntersectionTreeBound851
end XuGap.NativeSchwartz
