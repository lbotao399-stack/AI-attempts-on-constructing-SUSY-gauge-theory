import XuGap.ContactWitness

/-!
Analytic passage to zero from a scaled finite assignment estimate.
Take r to be the sixteenth root of the mesh. One power of r is reserved
for the subpower losses. The estimates are required for the actual rows.
-/
namespace XuGap.ContactLimit

open Filter Topology Finset XuGap.ContactWitness

theorem scaled {r B F : ℝ} {C P : ℕ} (rp : 0 < r) (r1 : r ≤ 1)
    (bp : 0 ≤ B) (gap : P < C)
    (paid : r ^ (2 * P + 1) * F ≤ B * r ^ (2 * C)) : F ≤ B * r := by
  have exp : r ^ (2 * C) ≤ r ^ (2 * P + 1 + 1) :=
    pow_le_pow_of_le_one rp.le r1 (by omega)
  apply le_of_mul_le_mul_left _ (pow_pos rp (2 * P + 1))
  calc
    _ ≤ _ := paid
    _ ≤ B * r ^ (2 * P + 1 + 1) := mul_le_mul_of_nonneg_left exp bp
    _ = _ := by rw [pow_succ]; ring

variable {ι X : Type*} [NormedAddCommGroup X]

/-- The constant does not depend on the rows selected at each N.
The same estimate covers every sub-sum of the complete assignment list. -/
theorem uniform_all_hits (D : Finset ι) (f : ι → X) (k j e' u' : ι → ℕ)
    (e u : ℕ) {r B : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (bp : 0 ≤ B)
    (scope : sufficient e u)
    (hits : ∀ i ∈ D, k i ≤ 3 ∧ j i ≤ k i ∧ e ≤ e' i + (k i - j i) ∧ u ≤ u' i + j i)
    (paid : ∀ i ∈ D, r ^ (2 * price (k i) + 1) * ‖f i‖ ≤
      B * r ^ (2 * (15 * e' i + 3 * u' i + 8 * j i))) :
    ‖∑ i ∈ D, f i‖ ≤ (D.card : ℝ) * B * r := by
  calc
    _ ≤ ∑ i ∈ D, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ D, B * r := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hk,hj,he,hu⟩ := hits i hi
      exact scaled rp r1 bp (all_hits _ _ _ _ _ _ hk hj he hu scope) (paid i hi)
    _ = _ := by simp [mul_assoc]

theorem vanishing (D : Finset ι) (f : ℕ → ι → X)
    (k j e' u' : ι → ℕ) (e u : ℕ) (r : ℕ → ℝ) (B : ℝ)
    (rp : ∀ᶠ n in atTop, 0 < r n) (r0 : Tendsto r atTop (𝓝 0))
    (bp : 0 ≤ B) (scope : sufficient e u)
    (hits : ∀ i ∈ D, k i ≤ 3 ∧ j i ≤ k i ∧ e ≤ e' i + (k i - j i) ∧ u ≤ u' i + j i)
    (paid : ∀ᶠ n in atTop, ∀ i ∈ D, r n ^ (2 * price (k i) + 1) * ‖f n i‖ ≤
      B * r n ^ (2 * (15 * e' i + 3 * u' i + 8 * j i))) :
    Tendsto (fun n => ∑ i ∈ D, f n i) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => (D.card : ℝ) * B * r n) atTop (𝓝 0) := by
    simpa using r0.const_mul ((D.card : ℝ) * B)
  apply squeeze_zero_norm' _ lim
  filter_upwards [rp, r0.eventually (gt_mem_nhds zero_lt_one), paid] with n h hn hpaid
  exact uniform_all_hits D (f n) k j e' u' e u h hn.le bp scope hits hpaid

end XuGap.ContactLimit
#print axioms XuGap.ContactLimit.scaled
#print axioms XuGap.ContactLimit.uniform_all_hits
#print axioms XuGap.ContactLimit.vanishing
