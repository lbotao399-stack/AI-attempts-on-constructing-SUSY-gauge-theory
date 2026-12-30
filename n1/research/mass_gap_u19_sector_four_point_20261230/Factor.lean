import SectorFourth.Pfaffian

/-! Factorization of two consecutive groups at zero cross covariance. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}

theorem wick_append (K : α → α → ℂ) (l r : List α) (h : ∀ a ∈ l, ∀ b ∈ r, K a b = 0) :
    wickValue K (l ++ r) = wickValue K l * wickValue K r := by
  cases hL : l with
  | nil => rw [List.nil_append, wick_nil, one_mul]
  | cons x l =>
    rw [hL] at h
    rw [List.cons_append, wick_cons, wick_cons, Finset.sum_mul]
    have e : (l ++ r).length = l.length + r.length := List.length_append
    rw [← Equiv.sum_comp (finCongr e.symm), Fin.sum_univ_add]
    have hz : ∀ j : Fin r.length,
        K x (l ++ r)[finCongr e.symm (Fin.natAdd l.length j)] = 0 := by
      intro j
      change K x ((l ++ r)[l.length + j.val]'(by simp)) = 0
      rw [List.getElem_append_right (by omega)]
      exact h x (List.mem_cons_self) _ (List.getElem_mem (by omega))
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    change (-1:ℂ)^i.val * K x ((l ++ r)[i.val]'(by simp; omega)) *
      wickValue K ((l ++ r).eraseIdx i.val) = _
    rw [List.getElem_append_left i.isLt, List.eraseIdx_append_of_lt_length i.isLt]
    change (-1:ℂ)^i.val * K x l[i] * wickValue K (l.eraseIdx i ++ r) = _
    rw [wick_append K (l.eraseIdx i) r (fun a ha =>
      h a (List.mem_cons_of_mem _ (List.eraseIdx_subset ha))), ← mul_assoc]
termination_by l.length
decreasing_by rw [hL]; simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

#print axioms SectorFourth.wick_append

end SectorFourth
end
