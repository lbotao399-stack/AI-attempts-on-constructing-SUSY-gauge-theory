import ActualOldCanonicalExteriorParitySwap432
import ActualChronologicalConnectedFullBank432

/-! The actual original external subset-bank product is
commutative ONLY on total-even (physical wedge parity =
external odd-marker parity) banks. This is the reason
actual restored finite enumerations may be reordered, not
a commutativity assumption on arbitrary exterior words.
Source-only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)
local notation "Bank"=>Finset E→Ext

def actualOldOddMarkCount432(odd:E→Bool)(I:Finset E):ℕ:=
  ∑i∈I,if odd i then 1 else 0

def actualOldEvenTotalBank432(odd:E→Bool)(F:Bank):Prop:=
  ∀I:Finset E,actualOldExteriorParity432 (actualOldOddMarkCount432 odd I) (F I)

theorem actualOldExternalCrossCountSwap432(odd:E→Bool)(I J:Finset E)
    (h:Disjoint I J):
    actualExternalCrossCount odd I J+actualExternalCrossCount odd J I=
      3*actualOldOddMarkCount432 odd I*actualOldOddMarkCount432 odd J:=by
  classical
  unfold actualExternalCrossCount actualOldOddMarkCount432
  rw [Finset.sum_comm (s:=J) (t:=I),←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij:i≠j:=fun he=>Finset.disjoint_left.mp h hi (he ▸ hj)
  by_cases h1:odd i <;> by_cases h2:odd j <;> by_cases h3:j<i
  all_goals
    simp [h1,h2,h3,lt_of_le_of_ne (le_of_not_gt h3) hij]

theorem actualOldExternalSignSwap432(odd:E→Bool)(I J:Finset E)
    (h:Disjoint I J):
    actualExternalProductSign odd I J*((-1:ℂ)^
      (actualOldOddMarkCount432 odd I*actualOldOddMarkCount432 odd J))=
      actualExternalProductSign odd J I:=by
  unfold actualExternalProductSign
  let a:=actualExternalCrossCount odd I J
  let b:=actualExternalCrossCount odd J I
  let c:=actualOldOddMarkCount432 odd I*actualOldOddMarkCount432 odd J
  have he:a+b=3*c:=by
    simpa [a,b,c,Nat.mul_assoc] using actualOldExternalCrossCountSwap432 odd I J h
  have hab:(a+c)%2=b%2:=by omega
  rw [←pow_add]
  calc
    _=(-1:ℂ)^((a+c)%2):=by
      nth_rw 1 [←Nat.mod_add_div (a+c) 2]
      simp [pow_add,pow_mul]
    _=(-1:ℂ)^(b%2):=by rw [hab]
    _=_:=by
      nth_rw 2 [←Nat.mod_add_div b 2]
      simp [pow_add,pow_mul]

theorem actualOldEvenTotalBankComm432(odd:E→Bool)(F G:Bank)
    (hF:actualOldEvenTotalBank432 odd F)(hG:actualOldEvenTotalBank432 odd G):
    actualEvaluatedExternalProduct odd F G=actualEvaluatedExternalProduct odd G F:=by
  classical
  funext S
  unfold actualEvaluatedExternalProduct
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (Finset E)))]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  by_cases h:Disjoint I J∧I∪J=S
  · have h':Disjoint J I∧J∪I=S:=⟨h.1.symm,by rwa [Finset.union_comm]⟩
    rw [if_pos h,if_pos h',actualOldExteriorParityCross432 _ _ _ _ (hF I) (hG J),
      smul_smul,actualOldExternalSignSwap432 odd I J h.1]
  · have h':¬(Disjoint J I∧J∪I=S):=fun hh=>h ⟨hh.1.symm,by rwa [Finset.union_comm]⟩
    rw [if_neg h,if_neg h']

/-- Actual sign cocycle on the ONLY admissible three pairwise
disjoint original external subsets. This gives associativity
of the ordinary square-zero marked bank product, with exact
external crossing and sorting signs. -/
theorem actualOldExternalCrossCountUnionLeft432(odd:E→Bool)(I J K:Finset E)
    (h:Disjoint I J):
    actualExternalCrossCount odd (I∪J) K=
      actualExternalCrossCount odd I K+actualExternalCrossCount odd J K:=by
  unfold actualExternalCrossCount
  exact Finset.sum_union h

theorem actualOldExternalCrossCountUnionRight432(odd:E→Bool)(I J K:Finset E)
    (h:Disjoint J K):
    actualExternalCrossCount odd I (J∪K)=
      actualExternalCrossCount odd I J+actualExternalCrossCount odd I K:=by
  unfold actualExternalCrossCount
  simp_rw [Finset.sum_union h,Finset.sum_add_distrib]

theorem actualOldExternalSignCocycle432(odd:E→Bool)(I J K:Finset E)
    (hij:Disjoint I J)(hjk:Disjoint J K):
    actualExternalProductSign odd I J*actualExternalProductSign odd (I∪J) K=
      actualExternalProductSign odd J K*actualExternalProductSign odd I (J∪K):=by
  unfold actualExternalProductSign
  rw [←pow_add,←pow_add,actualOldExternalCrossCountUnionLeft432 odd I J K hij,
    actualOldExternalCrossCountUnionRight432 odd I J K hjk]
  congr 1
  omega

end
end Step17Source.Occupied.HardTwo
