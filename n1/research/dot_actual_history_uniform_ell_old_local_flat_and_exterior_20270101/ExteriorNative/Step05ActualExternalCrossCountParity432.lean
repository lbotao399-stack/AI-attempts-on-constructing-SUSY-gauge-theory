import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/- Literal unchanged cross-count definition from ActualFullBankEmptyRead432. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E:Type*}[LinearOrder E][Fintype E]
def actualExternalCrossCount (odd:E→Bool) (I J:Finset E):ℕ:=
  ∑ i ∈ I, ∑ j ∈ J, if (odd i && odd j) then 1 + (if j < i then 1 else 0) else 0
end Step17Source.Occupied.HardTwo
end

/-! Exact original external sign cross-count algebra. On disjoint
external labels the reciprocal exponents sum to three times the
odd counts. This is the fixed exterior parity cancellation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E:Type*}[LinearOrder E][Fintype E]

def actualExternalOddCount432 (odd:E→Bool)(I:Finset E):ℕ:=
  (I.filter fun i=>odd i).card

theorem actualExternalCrossCount_swap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J):
    actualExternalCrossCount odd I J+actualExternalCrossCount odd J I=
      3*actualExternalOddCount432 odd I*actualExternalOddCount432 odd J:=by
  classical
  unfold actualExternalCrossCount actualExternalOddCount432
  rw [Finset.sum_comm (s:=J) (t:=I)]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  calc
    _=∑i∈I,∑j∈J,if odd i && odd j then 3 else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hne:i≠j:=by
        intro h
        subst j
        exact (Finset.disjoint_left.mp hd) hi hj
      rcases lt_or_gt_of_ne hne with hij|hji
      · cases hoi:odd i <;> cases hoj:odd j <;>
          simp [hoi,hoj,hij,not_lt_of_ge hij.le]
      · cases hoi:odd i <;> cases hoj:odd j <;>
          simp [hoi,hoj,hji,not_lt_of_ge hji.le]
    _=∑i∈I.filter (fun i=>odd i),∑j∈J.filter (fun j=>odd j),3:=by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      cases hi:odd i <;> simp [hi]
    _=3*(I.filter fun i=>odd i).card*(J.filter fun j=>odd j).card:=by
      simp [Finset.sum_const,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem actualExternalCrossCount_union_left432 (odd:E→Bool)(I J K:Finset E)
    (h:Disjoint I J):
    actualExternalCrossCount odd (I∪J) K=
      actualExternalCrossCount odd I K+actualExternalCrossCount odd J K:=by
  unfold actualExternalCrossCount
  exact Finset.sum_union h

theorem actualExternalCrossCount_union_right432 (odd:E→Bool)(I J K:Finset E)
    (h:Disjoint J K):
    actualExternalCrossCount odd I (J∪K)=
      actualExternalCrossCount odd I J+actualExternalCrossCount odd I K:=by
  unfold actualExternalCrossCount
  simp_rw [Finset.sum_union h,Finset.sum_add_distrib]

theorem actualExternalCrossCount_assoc432 (odd:E→Bool)(I J K:Finset E)
    (hIJ:Disjoint I J)(hJK:Disjoint J K):
    actualExternalCrossCount odd I J+actualExternalCrossCount odd (I∪J) K=
      actualExternalCrossCount odd J K+actualExternalCrossCount odd I (J∪K):=by
  rw [actualExternalCrossCount_union_left432 odd I J K hIJ,
    actualExternalCrossCount_union_right432 odd I J K hJK]
  omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualExternalCrossCount_swap432
#print axioms Step17Source.Occupied.HardTwo.actualExternalCrossCount_assoc432

