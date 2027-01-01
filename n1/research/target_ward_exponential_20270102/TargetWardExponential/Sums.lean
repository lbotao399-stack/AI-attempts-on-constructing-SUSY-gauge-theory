import TargetWardExponential.Twist

/-! Finite sums in the measured exterior algebra. These expansions keep the order of the two factors. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {ι : Type*}

theorem sum_left (L : Finset ι) (A : ι → Table J) (F : Table J) :
    conv p (∑ i ∈ L, A i) F = ∑ i ∈ L, conv p (A i) F := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [zero_conv]
  | @insert i L v h => rw [sum_insert v,sum_insert v,add_conv,h]

theorem sum_right (L : Finset ι) (A : ι → Table J) (F : Table J) :
    conv p F (∑ i ∈ L, A i) = ∑ i ∈ L, conv p F (A i) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [conv_zero]
  | @insert i L v h => rw [sum_insert v,sum_insert v,conv_add,h]

theorem mark_sum (L : Finset ι) (F : ι → Table J) (i : J) :
    mark p i (∑ j ∈ L, F j) = ∑ j ∈ L, mark p i (F j) := by
  funext s
  simp only [mark,Finset.sum_apply,mul_sum]

def act (L : Finset J) (A : J → Table J) (F : Table J) : Table J :=
  ∑ i ∈ L, along p i (A i) F

theorem act_sum (L : Finset J) (A : J → Table J) (M : Finset ι) (F : ι → Table J) :
    act p L A (∑ j ∈ M, F j) = ∑ j ∈ M, act p L A (F j) := by
  simp only [act,along,mark_sum,sum_right]
  rw [Finset.sum_comm]

omit [LinearOrder J] in
def Marked (L : Finset J) (A : J → Table J) : Prop := ∀ i ∈ L, Matches p i (A i)

end
end TargetWardExponential

#print axioms TargetWardExponential.sum_left
#print axioms TargetWardExponential.sum_right
#print axioms TargetWardExponential.mark_sum
#print axioms TargetWardExponential.act
#print axioms TargetWardExponential.act_sum
#print axioms TargetWardExponential.Marked
