import OddVacuum.Geometric

/-! The auxiliary mass is chosen locally. The proof uses no measurable selection because the comparison after optimization contains no auxiliary mass. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

variable {j : ℕ}

theorem radius {b c : ℝ} (p : 0 < b) (q : b ≤ 2*c) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ b = 2*c*m^2 := by
  have h := p.trans_le q
  refine ⟨Real.sqrt (b/(2*c)), Real.sqrt_pos.2 (div_pos p h), ?_, ?_⟩
  · exact Real.sqrt_le_one.mpr ((div_le_one h).mpr q)
  · rw [Real.sq_sqrt (div_pos p h).le,mul_div_cancel₀ _ h.ne']

theorem at_radius (a : ℕ → ℝ) {r : ℕ}
    (s : Stride a) (p : ∀ i, 0 ≤ a i) (z : ∀ i, a (2*i) = 0)
    (u : 0 < a (2*r+1)) (h : a (2*r+1) ≤ 2 * a (2*r+1+2)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ d : ℕ,
      (∑ i ∈ Finset.range d, a i * m^i) ≤ 2^(r+1) * (a (2*r+1) * m^(2*r+1)) := by
  obtain ⟨m,pm,bm,e⟩ := radius u h
  refine ⟨m,pm,bm,?_⟩
  intro d
  apply sum_price (s.tilt m pm.le) (fun i => mul_nonneg (p i) (pow_nonneg pm.le _))
    _ (mul_pos u (pow_pos pm _)) _ d
  · intro i
    simp [z]
  · rw [pow_add,e]
    ring

end OddVacuum

#print axioms OddVacuum.radius
#print axioms OddVacuum.at_radius
