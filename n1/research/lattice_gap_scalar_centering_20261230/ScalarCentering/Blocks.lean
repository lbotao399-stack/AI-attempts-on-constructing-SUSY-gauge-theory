import ScalarCentering.Selector

namespace ScalarCentering

/-- A finite lacunary series. N is the ultraviolet cutoff. -/
noncomputable def modes (X : Box) (N : ℕ) (w : ℕ → ℝ) (x : Point) :=
  ∑ j ∈ Finset.range N, w j * wave (X.a j) x

theorem sample_sum (X : Box) (N t : ℕ) (w : ℕ → ℝ) :
    sample X t (modes X N w) =
      ∑ j ∈ Finset.range N, w j * sample X t (wave (X.a j)) := by
  unfold sample gridSum modes
  rw [Finset.sum_comm, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, smul_eq_mul, mul_left_comm]

theorem one_block {X : Box} (hL : 3 ∣ X.L) {t N : ℕ} (ht : t < N) (w : ℕ → ℝ) :
    sample X t (modes X N w) - sample X (t+1) (modes X N w) = w t * X.side ^ 4 := by
  rw [sample_sum, sample_sum, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, select_mode hL, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' _ t, if_pos (Finset.mem_range.mpr ht)]

theorem modes_period (X : Box) (N : ℕ) (w : ℕ → ℝ) :
    OnTorus X.side (modes X N w) := by
  intro x i
  unfold modes
  exact Finset.sum_congr rfl fun j _ => by rw [wave_box X j x i]

end ScalarCentering

#print axioms ScalarCentering.sample_sum
#print axioms ScalarCentering.one_block
#print axioms ScalarCentering.modes_period
