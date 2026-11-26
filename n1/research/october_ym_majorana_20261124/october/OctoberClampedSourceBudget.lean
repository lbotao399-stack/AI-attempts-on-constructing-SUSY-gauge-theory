-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery

/-- After a forward deletion and reverse insertion, each surviving source
    degree is controlled by the same weighted maximum. -/
theorem clamped_pair_budget (r q : ℕ) {a g M : ℝ} (ha : 0 ≤ a) (hg : 0 < g)
    (I : ℕ → ℝ) (h : ∀ k, g^(q+k) * I (q+k) ≤ M) :
    g^q * (∑ k ∈ Finset.range (r+1), (r.choose k : ℝ) * a^k * I (q+k))
      ≤ (1+a/g)^r * M := by
  rw [Finset.mul_sum, add_comm 1 (a/g), add_pow, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have he : g^q * ((r.choose k : ℝ) * a^k * I (q+k)) =
      ((a/g)^k * (r.choose k : ℝ)) * (g^(q+k) * I (q+k)) := by
    rw [div_pow, pow_add]
    field_simp
  rw [he]
  simpa using mul_le_mul_of_nonneg_left (h k)
    (show 0 ≤ (a/g)^k * (r.choose k : ℝ) by positivity)

/-- The good integral supplies the vacuum and the bad integral incurs the
    same feedback price at every source order, including order zero. -/
theorem clamped_absorption {M I₀ δ : ℝ} (hδ : δ < 1)
    (h : M ≤ I₀ + δ*M) : M ≤ I₀/(1-δ) := by
  apply (le_div_iff₀ (sub_pos.mpr hδ)).mpr
  linarith

/-- One signed denominator for every order, after subtracting twice the
    negative vacuum contribution from the absolute vacuum. -/
theorem clamped_signed_source {M I₀ Z δ : ℝ}
    (hM : M ≤ I₀ + δ*M) (hZ : I₀-2*δ*M ≤ Z) : (1-3*δ)*M ≤ Z := by
  linarith

#print axioms clamped_pair_budget
#print axioms clamped_absorption
#print axioms clamped_signed_source
end OctoberRecovery
