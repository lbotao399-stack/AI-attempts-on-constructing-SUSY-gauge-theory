import ConnectedGas.Factorial

/-! Keep an arbitrary finite length cutoff. The empty word contributes one. Every positive length rooted at the empty set contributes zero. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [Fintype I]

def partialSum (N : ℕ) := ∑ n ∈ Finset.range (N+1), level A S p n

def positive (N : ℕ) := ∑ n ∈ Finset.range N, level A S p (n+1)

omit [DecidableEq T] in
theorem empty_word : level A S p 0 = 1 := by
  have ok (w : Fin 0 → I) : anchored A S w := fun i => Fin.elim0 i
  simp [level,term,ok,price]

omit [DecidableEq T] in
theorem none (n : ℕ) : level A ∅ p (n+1) = 0 := by
  simp [level,term,no_anchor]

omit [DecidableEq T] in
theorem split (N : ℕ) : partialSum A S p N = positive A S p N + 1 := by
  rw [partialSum,Finset.sum_range_succ',empty_word]
  rfl

omit [DecidableEq T] in
theorem no_roots (N : ℕ) : positive A ∅ p N = 0 := by
  simp [positive,none]

omit [DecidableEq T] in
include hp in
theorem level_nn (n : ℕ) : 0 ≤ level A S p n :=
  Finset.sum_nonneg fun _ _ => term_nn _ _ p hp _

include hp in
theorem positive_le (N : ℕ) :
    positive A S p (N+1) ≤ positive A (S.erase s) p (N+1) +
    ∑ i, if s ∈ A i then p i * partialSum A (S.erase s ∪ A i) p N else 0 := by
  have b := Finset.sum_le_sum (s := Finset.range (N+1)) fun n _ => level_le A S s p hp n
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.range (N+1)) (t := Finset.univ)] at b
  refine b.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  by_cases h : s ∈ A i
  · simp only [next,if_pos h,partialSum,Finset.mul_sum]
  · simp [next,h]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.partialSum
#print axioms XuGap.ConnectedGas.positive
#print axioms XuGap.ConnectedGas.empty_word
#print axioms XuGap.ConnectedGas.none
#print axioms XuGap.ConnectedGas.split
#print axioms XuGap.ConnectedGas.no_roots
#print axioms XuGap.ConnectedGas.level_nn
#print axioms XuGap.ConnectedGas.positive_le
