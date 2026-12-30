import XuGap.WardGramBlend
import XuGap.WardGramBounds

/-!
# Comparison of the full massive kernels

This is monotonicity of the quadratic forms on one fixed link field.
There is no assertion that a complex correlation is monotone.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem kernel_energy (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) (T : Kernel (slotCount n)) :
    energy (kernel U m * T) =
      energy T - ((1-m^2)/4) * energy ((first n - second U) * T) := by
  rw [pencil]
  exact blend_formula _ _ (first_unit _) (second_unit β U ha) T m

theorem monotone (ha : gaugeDensity β U ≠ 0)
    {m t : ℝ} (hm : 0 ≤ m) (ht : m ≤ t) : Dominated (kernel U m) (kernel U t) := by
  intro T
  rw [kernel_energy β U ha,kernel_energy β U ha]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by linarith [pow_le_pow_left₀ hm ht 2]) (energy_nonneg _)) _

theorem affine_square (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) (T : Kernel (slotCount n)) :
    energy (kernel U m * T) =
      (1 - m ^ 2) * energy (kernel U 0 * T) + m ^ 2 * energy T := by
  rw [kernel_energy β U ha,kernel_energy β U ha]
  ring

#print axioms XuGap.WardGram.kernel_energy
#print axioms XuGap.WardGram.monotone
#print axioms XuGap.WardGram.affine_square

end XuGap.WardGram
