import XuGap.TransportCommutator

/-! Localize the centered affine square without paying a multiple of the mean action. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


def energy (w u : ι → ℝ) := (u ⬝ᵥ taper w u) / 2

theorem taper_expand (w u v : ι → ℝ) (g : ℝ) :
    energy w (u + g • v) - energy w u =
      g^2 * energy w v + g * (v ⬝ᵥ taper w u) := by
  unfold energy dotProduct
  rw [← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum, Finset.mul_sum,
      div_eq_iff (by norm_num : (2:ℝ) ≠ 0), add_mul, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [taper, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem normal_residual (B : Matrix ι κ ℝ) (a : κ → ℝ) (f : ι → ℝ) :
    Bᵀ *ᵥ (B *ᵥ a + f) = (Bᵀ * B) *ᵥ a + Bᵀ *ᵥ f := by
  rw [mulVec_add, mulVec_mulVec]

omit [Fintype κ] in
theorem move_residual (B : Matrix ι κ ℝ) (w u : ι → ℝ) (χ : κ → ℝ) :
    Bᵀ *ᵥ taper w u =
      taper χ (Bᵀ *ᵥ u) - commute Bᵀ χ w u := by
  rw [commute, sub_sub_cancel]

theorem centered (B : Matrix ι κ ℝ) (w f : ι → ℝ) (χ a z : κ → ℝ) (g : ℝ) :
    energy w (B *ᵥ (a + g • z) + f) - energy w (B *ᵥ a + f) =
      g^2 * energy w (B *ᵥ z) +
      g * (z ⬝ᵥ (taper χ ((Bᵀ * B) *ᵥ a + Bᵀ *ᵥ f) -
        commute Bᵀ χ w (B *ᵥ a + f))) := by
  rw [mulVec_add, mulVec_smul, add_right_comm, taper_expand,
    pairing, move_residual B w _ χ, normal_residual]

#print axioms XuGap.LocalIndex.energy
#print axioms XuGap.LocalIndex.taper_expand
#print axioms XuGap.LocalIndex.normal_residual
#print axioms XuGap.LocalIndex.move_residual
#print axioms XuGap.LocalIndex.centered

end XuGap.LocalIndex
end
