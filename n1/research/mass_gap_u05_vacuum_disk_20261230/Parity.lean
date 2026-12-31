import SeaDisk.Lowest

/-! Mirroring the fourth power forces the Pfaffian itself to occupy just one mass parity. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}

theorem Mirrored.pure (h : Mirrored P) : P.comp (-X) = P ∨ P.comp (-X) = -P := by
  by_cases u : P = 0
  · simp [u]
  have a : (P.comp (-X)^2)^2 = (P^2)^2 := by
    rw [← pow_mul,← pow_mul]
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  rw [← pow_comp] at e
  have t := congrArg (fun Q : ℂ[X] => Q.coeff (2 * P.natTrailingDegree)) e
  have p : Even (2 * P.natTrailingDegree) := even_two.mul_right _
  dsimp only at t
  rw [flip_coeff,p.neg_one_pow,mul_one,coeff_neg,← lowest_power u] at t
  exact False.elim ((coeff_natTrailingDegree_ne_zero.mpr (pow_ne_zero 2 u))
    (by linear_combination t/2))

theorem Mirrored.parity (h : Mirrored P) (e : P.coeff j ≠ 0) :
    Even (j + P.natTrailingDegree) := by
  have q : P ≠ 0 := by intro g; simp [g] at e
  have u := coeff_natTrailingDegree_ne_zero.mpr q
  have c : ∃ s : ℂ, (s=1 ∨ s= -1) ∧ ∀ k : ℕ, P.coeff k ≠ 0 → (-1:ℂ)^k = s := by
    rcases h.pure with t|t
    · refine ⟨1,Or.inl rfl,fun k a => mul_left_cancel₀ a ?_⟩
      rw [← flip_coeff,t,mul_one]
    · refine ⟨-1,Or.inr rfl,fun k a => mul_left_cancel₀ a ?_⟩
      rw [← flip_coeff,t,coeff_neg,mul_neg_one]
  obtain ⟨s,h₁,h₂⟩ := c
  rw [← neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1),pow_add,h₂ j e,h₂ _ u]
  rcases h₁ with rfl|rfl <;> norm_num

#print axioms SeaDisk.Mirrored.pure
#print axioms SeaDisk.Mirrored.parity

end SeaDisk
end
