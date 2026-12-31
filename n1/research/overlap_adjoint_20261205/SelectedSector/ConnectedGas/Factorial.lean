import ConnectedGas.Weights

/-! Reinsert the chosen letter at each of the n+1 possible positions. The original 1/(n+1)! cancels the number of positions exactly, even when the values coincide. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [Fintype I]

def level (n : ℕ) := ∑ w : Fin n → I, term A S p w

def next (i : I) (n : ℕ) :=
  if s ∈ A i then p i * level A (S.erase s ∪ A i) p n else 0

theorem position_sum (j : Fin (n+1)) :
    (∑ w : Fin (n+1) → I, mark A S s p w j) =
    (∑ i, next A S s p i n) / (n+1:ℝ) := by
  let e : (I × (Fin n → I)) ≃ (Fin (n+1) → I) := Fin.insertNthEquiv (fun _ => I) j
  rw [← Equiv.sum_comp e (fun w => mark A S s p w j),Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a (w : Fin n → I) : e (i,w) j = i := Fin.insertNth_apply_same (α := fun _ => I) j i w
  have d (w : Fin n → I) : e (i,w) ∘ j.succAbove = w :=
    funext fun v => Fin.insertNth_apply_succAbove (α := fun _ => I) j i w v
  simp only [mark,a,d,next]
  by_cases h : s ∈ A i
  · simp only [if_pos h,level,Finset.mul_sum,Finset.sum_div]
  · simp [h]

theorem cancel_positions (n : ℕ) :
    (∑ w : Fin (n+1) → I, ∑ i, mark A S s p w i) =
      ∑ i, next A S s p i n := by
  rw [Finset.sum_comm]
  simp only [position_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel₀ _ (by positivity)

include hp in
theorem level_le (n : ℕ) :
    level A S p (n+1) ≤ level A (S.erase s) p (n+1) + ∑ i, next A S s p i n := by
  unfold level
  rw [← cancel_positions,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ => mark_cover A S s p hp w

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.level
#print axioms XuGap.ConnectedGas.next
#print axioms XuGap.ConnectedGas.position_sum
#print axioms XuGap.ConnectedGas.cancel_positions
#print axioms XuGap.ConnectedGas.level_le
