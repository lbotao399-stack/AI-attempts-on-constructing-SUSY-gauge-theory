import TargetThinVolume.Radii

/-! The smallest reserve is one two-hundredth of a power for four slots. Divide it between the slow factor and the fixed loss. -/

namespace TargetThinVolume
noncomputable section
open TargetThinQuotient TargetReconstruction.Cells TargetReconstruction.Cells.Board
open Filter Topology
variable {k m : ℕ} {w A D r U b : ℝ} {X M : ℕ → ℝ}
theorem absorb {K u l η y : ℝ} (h : 1 ≤ u) (s : 1 ≤ l)
    (a : l ^ 3 ≤ u ^ η) (c : K ≤ u ^ η) (f : 2 * η + -degree k w = y) :
    K * l * u ^ (-degree k w) ≤ u ^ y := by
  have p : 0 < u := zero_lt_one.trans_le h
  have l₁ : l ≤ u ^ η := by
    have e : l ^ 1 ≤ l ^ 3 := pow_le_pow_right₀ s (by decide : (1 : ℕ) ≤ 3)
    rw [pow_one] at e
    exact e.trans a
  have e : y = η + η + -degree k w := by linarith
  rw [e,Real.rpow_add p,Real.rpow_add p]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul c l₁ (zero_le_one.trans s) (Real.rpow_pos_of_pos p _).le)
    (Real.rpow_pos_of_pos p _).le

theorem at_scale (g : growth X M) (h : k ≤ 4) (a : 0 ≤ A) (d : 0 < D) (s : 0 < r) :
    ∀ᶠ q in atTop, 1 ≤ M q / D ∧
      perCell k m w (slow A (X q))⁻¹ r (M q / D) U b ≤
        (M q) ^ (-(w+1) + 8/100) := by
  let η := (degree k w - (w+1-8/100)) / 2
  have u : 0 < η := half_pos (sub_pos.mpr (slack h))
  have t := growth_large g
  have e : Tendsto (fun q => M q ^ η) atTop atTop :=
    (tendsto_rpow_atTop u).comp t
  filter_upwards [power g (mul_nonneg (Nat.cast_nonneg k) a) u,
    t.eventually (eventually_ge_atTop D),
    e.eventually (eventually_ge_atTop (constant k m w D r U b))] with q bq c y
  have pos : 0 < M q := d.trans_le c
  rw [exact_radius pos d s]
  exact ⟨(one_le_div d).mpr c,absorb bq.1 bq.2.1 bq.2.2 y (by unfold η; ring)⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.absorb
#print axioms TargetThinVolume.at_scale
