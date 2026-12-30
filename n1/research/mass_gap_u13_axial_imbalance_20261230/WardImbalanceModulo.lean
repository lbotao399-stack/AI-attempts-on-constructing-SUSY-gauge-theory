import XuGap.WardImbalancePhase
import XuGap.WardImbalanceAbsorb

/-!
# The level-eight observation is bounded even on high sectors
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def loss (x : ℝ) := 1 - wave x

theorem wave_period (x : ℝ) (n : ℤ) : wave (x + 8*n) = wave x := by
  unfold wave
  rw [show Real.pi*(x+8*n)/4 = Real.pi*x/4 + n*(2*Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

theorem wave_class (j : ℤ) : wave (j:ℝ) = wave ((j%8:ℤ):ℝ) := by
  have h := wave_period ((j%8:ℤ):ℝ) (j/8)
  rw [show (((j%8:ℤ):ℝ) + 8*((j/8:ℤ):ℝ)) = (j:ℝ) by
    exact_mod_cast show j%8 + 8*(j/8) = j by omega] at h
  exact h

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_four : wave 4 = -1 := by
  rw [wave,show Real.pi*4/4 = Real.pi by ring,Real.cos_pi]

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x := sub_nonneg.mpr (Real.cos_le_one _)

theorem loss_le (x : ℝ) : loss x ≤ 2 := by
  unfold loss wave
  linarith only [Real.neg_one_le_cos (Real.pi*x/4)]

theorem loss_charge (x : ℝ) : loss x ≤ 2 * occupied x := by
  by_cases h : x = 0
  · simp [loss,h,wave_zero,occupied]
  rw [occupied,if_neg h,mul_one]
  exact loss_le x

theorem loss_modulo (j : ℤ) :
    loss (j:ℝ) ≤ 2 * occupied ((j%8:ℤ):ℝ) := by
  rw [loss,wave_class]
  exact loss_charge _

theorem loss_four (j : ℤ) (hj : (4:ℤ) ∣ j) :
    loss (j:ℝ) = 2 * occupied ((j%8:ℤ):ℝ) := by
  rw [loss,wave_class]
  have hs : j%8 = 0 ∨ j%8 = 4 := by omega
  rcases hs with hs | hs
  · simp [hs,wave_zero,occupied]
  · norm_num [hs,wave_four,occupied]

#print axioms XuGap.WardImbalance.loss
#print axioms XuGap.WardImbalance.wave_period
#print axioms XuGap.WardImbalance.wave_class
#print axioms XuGap.WardImbalance.wave_zero
#print axioms XuGap.WardImbalance.wave_four
#print axioms XuGap.WardImbalance.loss_nonneg
#print axioms XuGap.WardImbalance.loss_le
#print axioms XuGap.WardImbalance.loss_charge
#print axioms XuGap.WardImbalance.loss_modulo
#print axioms XuGap.WardImbalance.loss_four

end XuGap.WardImbalance
