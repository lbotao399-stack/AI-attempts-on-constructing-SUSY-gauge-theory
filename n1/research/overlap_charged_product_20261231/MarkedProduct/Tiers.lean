import MarkedProduct.Index
import MarkedProduct.Power

/-! Eventual lower thresholds and an integral polynomial ceiling on the geometric sampling grid. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

variable (r : Rates) (a : ℝ) {h : ℝ}

theorem diverges (p : 0 < h) :
    Tendsto (fun m => r.floor * (len (tier a h r.L m))^r.low) atTop atTop := by
  exact (tendsto_rpow_atTop (low_pos r) |>.comp (tier_large a p r.step)).const_mul_atTop
    (floor_pos r)

theorem polynomial (p : 0 < h) :
    ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      r.ceiling * (len (tier a h r.L m))^r.high ≤ K * (len m)^k := by
  obtain ⟨B,e,v⟩ := tier_linear a p r.step
  obtain ⟨k,t⟩ := exists_nat_gt r.high
  refine ⟨r.ceiling * B^k,k,mul_pos (ceiling_pos r) (pow_pos e _),?_⟩
  filter_upwards [v] with m u
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (ceiling_pos r).le
  have y := Real.rpow_le_rpow_of_exponent_le (len_min (tier a h r.L m)) t.le
  rw [Real.rpow_natCast] at y
  exact y.trans (pow_le_pow_left₀ (len_pos _).le u k)

theorem thresholds (p : 0 < h) :
    ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ D : ℝ, ∀ᶠ m : ℕ in atTop,
      ∀ v β N, Witness r v β (tier a h r.L m) N →
      D ≤ |first v (tier a h r.L m)| ∧ |first v (tier a h r.L m)| ≤ K * (len m)^k := by
  obtain ⟨K,k,e,t⟩ := polynomial r a p
  refine ⟨K,k,e,fun D => ?_⟩
  filter_upwards [t,(diverges r a p).eventually (eventually_ge_atTop D)] with m w f
  intro v β N g
  have d := actual_power r g
  exact ⟨f.trans d.1, d.2.trans w⟩

end MarkedProduct

#print axioms MarkedProduct.diverges
#print axioms MarkedProduct.polynomial
#print axioms MarkedProduct.thresholds
