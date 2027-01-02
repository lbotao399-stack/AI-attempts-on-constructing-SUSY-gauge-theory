import TargetLocalNoise.Composition

/-! One radius per derivative order. A higher sensitivity costs one noise factor even when this radius is smaller than one. -/

namespace TargetLocalNoise
noncomputable section
def loss (d : ℝ) := d * (1+d)^5

theorem loss_pos {d : ℝ} (hd : 0 ≤ d) : 0 ≤ loss d := by
  unfold loss
  positivity

theorem book {d : ℝ} (hd : 0 ≤ d) {j : ℕ} (hj : j ≤ 5) :
    d * (1+d)^j ≤ loss d := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1+d) hj) hd

theorem shift {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {k : ℕ} (hk : k ≤ 6) :
    (r+d)^k ≤ r^k + k * loss d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show r+d ≤ 1+d by linarith) k) hd
    have hl := (hh.trans (book hd (by omega)))
    have h0 := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (loss_pos hd)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right h hr, mul_le_of_le_one_right h0 hr']

theorem radius {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {k : ℕ} (h3 : 3 ≤ k) (hk : k ≤ 6) :
    ∃ D : ℝ, r + d ≤ D ∧ (∀ i : ℕ, 1 ≤ i → i ≤ k → d ≤ D ^ i) ∧
      D ^ k ≤ r^3 + 6 * loss d := by
  let w := d ^ ((k : ℝ)⁻¹)
  have hw : 0 ≤ w := Real.rpow_nonneg hd _
  have hpow : w ^ k = d := Real.rpow_inv_natCast_pow hd (by omega)
  let D := max (r+d) w
  have hm : r+d ≤ D := le_max_left _ _
  have hw' : w ≤ D := le_max_right _ _
  have hD : 0 ≤ D := hw.trans hw'
  refine ⟨D,hm,?_,?_⟩
  · intro i hi hik
    rcases le_total D 1 with h|h
    · exact (hpow.ge.trans (pow_le_pow_left₀ hw hw' k)).trans
        (pow_le_pow_of_le_one hD h hik)
    · exact (show d ≤ D ^ 1 by simpa using (show d ≤ D by linarith)).trans
        (pow_le_pow_right₀ h hi)
  rcases le_total w (r+d) with h|h
  · rw [show D = r+d from max_eq_left h]
    refine (shift hd hr hr' hk).trans (add_le_add (pow_le_pow_of_le_one hr hr' h3) ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (loss_pos hd)
  · rw [show D = w from max_eq_right h,hpow]
    have he : d ≤ loss d := by simpa using (book hd (Nat.zero_le 5))
    linarith [show 0 ≤ r ^ 3 by positivity]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.loss
#print axioms TargetLocalNoise.loss_pos
#print axioms TargetLocalNoise.book
#print axioms TargetLocalNoise.shift
#print axioms TargetLocalNoise.radius
