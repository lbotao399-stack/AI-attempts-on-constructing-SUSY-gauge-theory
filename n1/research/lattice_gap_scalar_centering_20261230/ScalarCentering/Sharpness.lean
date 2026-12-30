import ScalarCentering.EvenExample

namespace ScalarCentering

/-- No uniform estimate on the torus at the endpoint, even with real,
mean-zero coefficients respecting every coordinate reflection. Here the
array and the test are constructed together for a single cutoff. The
third derivative modulus and sup bounds do not depend on that cutoff. -/
theorem endpoint_obstruction (X : Box) (hL : 3 ∣ X.L) {ε : ℝ}
    (hγ : 0 < 1/10 + ε) (h1 : 1/10 + ε < 1) (s : ℕ) (B : ℝ) :
    ∃ (N : ℕ) (R : Levels X N ℝ ℝ) (f : Point → ℝ),
      s ≤ N ∧ Priced R 1 ε ∧
      (∀ t < N, ∀ i, Respects i LinearMap.id LinearMap.id (R.c t)) ∧
      (∀ t < N, uniform R f t = 0) ∧
      OnTorus X.side f ∧ Localized X.side X.side f ∧
      (∀ x, ‖f x‖ ≤ 1 / (1 - (X.L : ℝ)^(-(1/10 + ε)))) ∧
      ThirdHolder X X.side (thirdCost X (1/10 + ε)) (1/10 + ε) f ∧
      ∀ lead, B < ‖kept R f s lead - translated R f lead‖ := by
  have hside := side_pos X
  have hh := X.hpos
  have hp : 0 < X.side ^ 4 / X.h ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (X.side ^ 4 / X.h ^ 2))
  let N := s + k
  have hs : s ≤ N := Nat.le_add_right _ _
  refine ⟨N, exampleLevels X N ε, modes X N (weights X (1/10 + ε)), hs,
    example_priced X N ε, fun _ ht => example_even X ht ε,
    fun _ ht => example_mean X ht ε _, modes_period X N _, torus_support X _,
    modes_sup X N hγ, admissible_modes X N hγ h1, ?_⟩
  intro lead
  rw [sharp_marks hL hs ε lead, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), show N - s = k by omega]
  exact (div_lt_iff₀ hp).mp hk

end ScalarCentering

#print axioms ScalarCentering.endpoint_obstruction
