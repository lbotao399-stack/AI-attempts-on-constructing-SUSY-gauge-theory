import XuGap.TransportFluctuation

/-! Localize the constant mode on the buffered columns. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


omit [Fintype κ] in
theorem residual_small (B : Matrix ι κ ℝ) (w u : ι → ℝ) (χ : κ → ℝ) (i : κ)
    {D M T h : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T) (hχ : |χ i| ≤ 1)
    (hl : ∀ j, B j i ≠ 0 → |χ i - w j| ≤ D)
    (hu : ∀ j, |u j| ≤ T) (hb : ∑ j, |B j i| ≤ M)
    (hr : |(Bᵀ *ᵥ u) i| ≤ h) :
    |(Bᵀ *ᵥ taper w u) i| ≤ h + M*D*T := by
  rw [move_residual B w u χ, Pi.sub_apply]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [taper_formula, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans hr
  · exact commute_small _ _ _ _ _ hd ht hl hu hb

theorem local_cross (s : Finset κ) (z h : κ → ℝ)
    {M D : ℝ} (hm : 0 ≤ M) (hz : ∀ i ∈ s, |z i| ≤ M)
    (hh : ∀ i ∈ s, |h i| ≤ D) (hs : ∀ i ∉ s, h i = 0) :
    |z ⬝ᵥ h| ≤ (s.card:ℝ)*M*D := by
  have a : z ⬝ᵥ h = ∑ i ∈ s, z i * h i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    rw [hs i hi, mul_zero]
  rw [a]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, M * D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hz i hi) (hh i hi) (abs_nonneg _) hm
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem square_increment (B : Matrix ι κ ℝ) (a z : κ → ℝ) (f w : ι → ℝ)
    (g : ℝ) {M : ℝ} (h : |(g • z) ⬝ᵥ (Bᵀ *ᵥ taper w (B *ᵥ a + f))| ≤ M) :
    energy w (B *ᵥ (a + g • z) + f) - energy w (B *ᵥ a + f)
      ≤ g^2 * energy w (B *ᵥ z) + M := by
  rw [mulVec_add, mulVec_smul, add_right_comm, taper_expand, pairing]
  rw [smul_dotProduct, smul_eq_mul] at h
  exact add_le_add le_rfl (le_trans (le_abs_self _) h)

#print axioms XuGap.LocalIndex.residual_small
#print axioms XuGap.LocalIndex.local_cross
#print axioms XuGap.LocalIndex.square_increment

end XuGap.LocalIndex
end
