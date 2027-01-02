import ConnectedGas.Delete

/-! Price ordered occurrences with the exponential divisor. A mark at a specified position removes exactly one factorial factor. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)

def price (w : Fin n → I) := (∏ i, p (w i)) / (n.factorial : ℝ)

open Classical in
def term (w : Fin n → I) := if anchored A S w then price p w else 0

def mark (w : Fin (n+1) → I) (i : Fin (n+1)) :=
  if s ∈ A (w i) then
    p (w i) * term A (S.erase s ∪ A (w i)) p (w ∘ i.succAbove) / (n+1:ℝ)
  else 0

include hp in
theorem price_nn (w : Fin n → I) : 0 ≤ price p w :=
  div_nonneg (Finset.prod_nonneg fun i _ => hp (w i)) (Nat.cast_nonneg _)

omit [DecidableEq T] in
include hp in
theorem term_nn (w : Fin n → I) : 0 ≤ term A S p w := by
  unfold term
  split
  · exact price_nn p hp _
  · exact le_rfl

include hp in
theorem mark_nn (w : Fin (n+1) → I) (i : Fin (n+1)) : 0 ≤ mark A S s p w i := by
  unfold mark
  split
  · exact div_nonneg (mul_nonneg (hp _) (term_nn _ _ p hp _)) (by positivity)
  · exact le_rfl

theorem mark_eq (w : Fin (n+1) → I) (hw : anchored A S w) (i : Fin (n+1))
    (hit : s ∈ A (w i)) : mark A S s p w i = price p w := by
  rw [mark,if_pos hit,term,if_pos (drop_at A S s w hw i hit),price,price,
    Fin.prod_univ_succAbove (fun j => p (w j)) i,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  ring

include hp in
theorem mark_cover (w : Fin (n+1) → I) :
    term A S p w ≤ term A (S.erase s) p w + ∑ i, mark A S s p w i := by
  have b := term_nn A (S.erase s) p hp w
  have z := fun i (_ : i ∈ Finset.univ) => mark_nn A S s p hp w i
  by_cases e : anchored A S w
  · rw [term,if_pos e]
    by_cases t : ∃ i, s ∈ A (w i)
    · obtain ⟨i,hi⟩ := t
      exact (mark_eq A S s p w e i hi).symm.trans_le
        ((Finset.single_le_sum z (Finset.mem_univ i)).trans (le_add_of_nonneg_left b))
    · rw [term,if_pos (unhit A S s w e fun i h => t ⟨i,h⟩)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg z)
  · rw [term,if_neg e]
    exact add_nonneg b (Finset.sum_nonneg z)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.price
#print axioms XuGap.ConnectedGas.term
#print axioms XuGap.ConnectedGas.mark
#print axioms XuGap.ConnectedGas.price_nn
#print axioms XuGap.ConnectedGas.term_nn
#print axioms XuGap.ConnectedGas.mark_nn
#print axioms XuGap.ConnectedGas.mark_eq
#print axioms XuGap.ConnectedGas.mark_cover
