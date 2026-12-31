import MarkedProduct.Harmonic

/-! Pointwise linear comparison and bounded increments suffice for the weighted common-cut argument. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

structure Track (β : ℕ → ℝ) (a A D : ℝ) (q : ℕ) : Prop where
  pos : 0 < a
  top : 0 < A
  bound : 0 ≤ D
  lo : ∀ j ≤ q, a * len j ≤ β j
  hi : ∀ j ≤ q, β j ≤ A * len j
  step : ∀ j < q, |β (j+1) - β j| ≤ D

variable {β : ℕ → ℝ} {a A D : ℝ} {j q : ℕ} (v : Track β a A D q)

include v

theorem beta_pos (p : j ≤ q) : 0 < β j :=
  (mul_pos v.pos (len_pos j)).trans_le (v.lo j p)

theorem inverse_step (p : j < q) :
    |(β j)⁻¹ - (β (j+1))⁻¹| ≤
      D / a^2 * ((len j)⁻¹ - (len (j+1))⁻¹) := by
  have b := beta_pos v p.le
  have c := beta_pos v (Nat.succ_le_of_lt p)
  have e : (β j)⁻¹ - (β (j+1))⁻¹ = (β (j+1) - β j) / (β j * β (j+1)) := by
    field_simp
  rw [e,abs_div,abs_of_pos (mul_pos b c),shrink,div_mul_div_comm,mul_one]
  refine (div_le_div_of_nonneg_right (v.step j p) (mul_pos b c).le).trans ?_
  apply div_le_div_of_nonneg_left v.bound (mul_pos (pow_pos v.pos 2)
    (mul_pos (len_pos j) (len_pos (j+1))))
  rw [sq, mul_mul_mul_comm]
  exact mul_le_mul (v.lo j p.le) (v.lo (j+1) p) (mul_pos v.pos (len_pos _)).le b.le

theorem variation :
    |(β q)⁻¹| + ∑ j ∈ Finset.range q, |(β j)⁻¹ - (β (j+1))⁻¹| ≤ a⁻¹ + D / a^2 := by
  apply add_le_add
  · rw [abs_of_pos (inv_pos.mpr (beta_pos v le_rfl))]
    apply (inv_le_inv₀ (beta_pos v le_rfl) v.pos).mpr
    exact (le_mul_of_one_le_right v.pos.le (len_min q)).trans (v.lo q le_rfl)
  · apply (Finset.sum_le_sum (fun j hj => inverse_step v (Finset.mem_range.mp hj))).trans
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (div_nonneg v.bound (sq_nonneg _)) (difference_sum q)

theorem weight_sum :
    A⁻¹ * (Real.log (len q) - 1) ≤ ∑ j ∈ Finset.range q, (β (j+1))⁻¹ ∧
    (∑ j ∈ Finset.range q, (β (j+1))⁻¹) ≤ a⁻¹ * Real.log (len q) := by
  obtain ⟨l,h⟩ := harmonic q
  constructor
  · apply (mul_le_mul_of_nonneg_left l (inv_pos.mpr v.top).le).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have p : j+1 ≤ q := Finset.mem_range.mp hj
    rw [← mul_inv_rev, mul_comm (len (j+1))]
    exact (inv_le_inv₀ (mul_pos v.top (len_pos _)) (beta_pos v p)).mpr (v.hi _ p)
  · apply le_trans _ (mul_le_mul_of_nonneg_left h (inv_pos.mpr v.pos).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have p : j+1 ≤ q := Finset.mem_range.mp hj
    rw [← mul_inv_rev, mul_comm (len (j+1))]
    exact (inv_le_inv₀ (beta_pos v p) (mul_pos v.pos (len_pos _))).mpr (v.lo _ p)

end MarkedProduct

#print axioms MarkedProduct.beta_pos
#print axioms MarkedProduct.inverse_step
#print axioms MarkedProduct.variation
#print axioms MarkedProduct.weight_sum
