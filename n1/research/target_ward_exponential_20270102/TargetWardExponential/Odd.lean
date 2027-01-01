import TargetWardExponential.Algebra

/-! Read the coefficient of two independent left odd markers. The inner parity sign comes from moving the odd operation through the remaining source. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def markedOdd (i : J) (Q : E →ₗ[ℂ] E) (F : Finset J → E) (s : Finset J) :=
  if i ∈ s then (shuffle p {i} (s.erase i) * parity p (s.erase i)) • Q (F (s.erase i))
  else 0

theorem odd_single (i : J) (Q : E →ₗ[ℂ] E) (F : Finset J → E) :
    markedOdd p i Q F {i} = Q (F ∅) := by
  simp [markedOdd,parity,right_empty]

theorem odd_pair {i j : J} (l : i < j) (a : p i = true) (b : p j = true)
    (Q T : E →ₗ[ℂ] E) (F : Finset J → E) :
    markedOdd p i Q (markedOdd p j T F) {i,j} -
      markedOdd p j T (markedOdd p i Q F) {i,j} = -(Q (T (F ∅)) + T (Q (F ∅))) := by
  have f : ({i,j} : Finset J).erase i = {j} := by simp [l.ne]
  have g : ({i,j} : Finset J).erase j = {i} := by ext x; simp only [mem_erase,mem_insert,mem_singleton]; grind
  rw [markedOdd,if_pos (by simp),f,odd_single,markedOdd,if_pos (by simp),g,odd_single]
  simp [shuffle,TargetGradedClusters.swap,phase,parity,a,b,l,l.not_gt]
  abel

theorem unmark_iff {i j : J} (l : i < j) (a : p i = true) (b : p j = true)
    (Q T : E →ₗ[ℂ] E) (F : Finset J → E) :
    markedOdd p i Q (markedOdd p j T F) {i,j} =
      markedOdd p j T (markedOdd p i Q F) {i,j} ↔
    Q (T (F ∅)) + T (Q (F ∅)) = 0 := by
  rw [← sub_eq_zero,odd_pair p l a b,neg_eq_zero]

end
end TargetWardExponential

#print axioms TargetWardExponential.markedOdd
#print axioms TargetWardExponential.odd_single
#print axioms TargetWardExponential.odd_pair
#print axioms TargetWardExponential.unmark_iff
