import XuGap.ConeLow

/-!
# Telescoping in operator norm and taking the strict limit only on the vacuum
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

theorem low_energy : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 < E ∧ E ≤ 1/8 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with E he hu
  exact ⟨he,le_of_lt hu⟩

variable {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → ℕ → Y}

theorem telescope_head (h : ∀ m, Tendsto (fun E => ‖f E m - f E (m+1)‖ / E^5)
    (𝓝[>] 0) (𝓝 0)) (n : ℕ) :
    Tendsto (fun E => ‖f E 0 - f E n‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := ih.add (h n)
    rw [add_zero] at g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g ?_ ?_
    · filter_upwards [low_energy] with E he
      exact div_nonneg (norm_nonneg _) (pow_nonneg he.1.le _)
    filter_upwards [low_energy] with E he
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg he.1.le _)

theorem telescope_strict {K : ℝ}
    (b : ∀ E, 0 < E → E ≤ 1/8 → ∀ n, ‖f E n‖ ≤ K * (1/2:ℝ)^(3*n) * E^5)
    (h : ∀ m, Tendsto (fun E => ‖f E m - f E (m+1)‖ / E^5)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E => ‖f E 0‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [low_energy] with E he
    exact ha.trans_le (div_nonneg (norm_nonneg _) (pow_nonneg he.1.le _))
  intro a ha
  have ht : Tendsto (fun n : ℕ => K * (1/2:ℝ)^(3*n)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2)^3)
        (by norm_num)).const_mul K
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos ha))).exists
  filter_upwards [low_energy,(telescope_head h n).eventually (gt_mem_nhds (half_pos ha))]
    with E he hg
  have hb := (div_le_iff₀ (pow_pos he.1 5)).mpr (b E he.1 he.2 n)
  change K * (1/2:ℝ)^(3*n) < a/2 at hn
  change ‖f E 0 - f E n‖ / E^5 < a/2 at hg
  have hx := div_le_div_of_nonneg_right (norm_sub_norm_le (f E 0) (f E n))
    (pow_nonneg he.1.le 5)
  rw [sub_div] at hx
  linarith

theorem shell_power_exact (m : ℕ) :
    (shrinkingTransfer 1 m)^((3:ℝ)/2) = (1/2:ℝ)^(3*m) := by
  have e : shrinkingTransfer 1 m = ((1/2:ℝ)^m)^2 := by
    rw [shrinkingTransfer,one_mul,← pow_mul,mul_comm m 2,pow_mul]
    norm_num
  rw [e,← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [Nat.mul_comm,pow_mul, ← Real.rpow_natCast _ 3]
  norm_num

#print axioms XuGap.low_energy
#print axioms XuGap.telescope_head
#print axioms XuGap.telescope_strict
#print axioms XuGap.shell_power_exact

end XuGap
