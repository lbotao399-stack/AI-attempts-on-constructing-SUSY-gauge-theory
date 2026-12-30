import SectorFourth.Pfaffian

/-! One leg without a possible partner makes the full reading zero. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}

theorem wick_isolated (K : α → α → ℂ) (l : List α) (x : α) (hx : x ∈ l)
    (hr : ∀ a, K x a = 0) (hc : ∀ a, K a x = 0) : wickValue K l = 0 := by
  cases hL : l with
  | nil => simp [hL] at hx
  | cons a w =>
    rw [hL] at hx
    rw [wick_cons]
    apply Finset.sum_eq_zero
    intro i _
    rcases List.mem_cons.mp hx with h | h
    · subst a; rw [hr, mul_zero, zero_mul]
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp h
    by_cases hi : j = i.val
    · subst j
      have hi' : w[i] = x := he
      rw [hi', hc, mul_zero, zero_mul]
    have he' : x ∈ w.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨j,hj,hi,he⟩
    rw [wick_isolated K _ x he' hr hc, mul_zero]
termination_by l.length
decreasing_by rw [hL]; simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

#print axioms SectorFourth.wick_isolated

end SectorFourth
end
