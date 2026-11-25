-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG Filter
open scoped Topology

/-- Every fixed power of the last block size divided by the actual fine
    lattice side vanishes uniformly over all physical periods. -/
theorem block_power_over_side (S : Schedule) (gentle : S.Gentle) (d : ℕ) :
    (∀ᶠ s in atTop, ∀ p : ℕ, ((S.block s).val:ℝ)^d / (S.side (s+1) p).val ≤
      Real.exp (-(S.scale s / 2)) / (S.period p).val) ∧
    ∀ k : ℕ → ℕ, Tendsto (fun s => ((S.block s).val:ℝ)^d / (S.side (s+1) (k s)).val)
      atTop (𝓝 0) := by
  have small : Tendsto (fun s => (d:ℝ) * (Real.log (S.block s).val / S.scale s)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using gentle.const_mul (d:ℝ)
  have bound : ∀ᶠ s in atTop, ∀ p : ℕ, ((S.block s).val:ℝ)^d / (S.side (s+1) p).val ≤
      Real.exp (-(S.scale s / 2)) / (S.period p).val := by
    filter_upwards [S.divergent.eventually_gt_atTop 0,small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
      with s positive hs
    intro p
    have price : (d:ℝ) * Real.log (S.block s).val ≤ S.scale s / 2 := by
      rw [← mul_div_assoc,div_lt_iff₀ positive] at hs
      linarith
    have denom : ((S.denominator s).val:ℝ) = Real.exp (S.scale s) := by
      simp only [Schedule.scale,Schedule.a,inv_inv]
      exact (Real.exp_log (by exact_mod_cast (S.denominator s).property)).symm
    have block : 1 ≤ ((S.block s).val:ℝ) := by exact_mod_cast (S.block s).property
    have blockpos : 0 < ((S.block s).val:ℝ) := zero_lt_one.trans_le block
    have numerator : ((S.block s).val:ℝ)^d ≤ Real.exp (S.scale s / 2) := by
      rw [← Real.exp_log (pow_pos blockpos d),Real.log_pow]
      exact Real.exp_le_exp.mpr price
    have ratio : ((S.block s).val:ℝ)^d / ((S.denominator s).val:ℝ) ≤ Real.exp (-(S.scale s / 2)) := by
      rw [denom]
      refine (div_le_div_of_nonneg_right numerator (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_sub]
      congr 1
      ring
    have period : 0 < ((S.period p).val:ℝ) := by exact_mod_cast (S.period p).property
    have sideBound : ((S.period p).val:ℝ) * (S.denominator s).val ≤ (S.side (s+1) p).val := by
      simp only [Schedule.side,PNat.mul_coe,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (S.den_strict (Nat.lt_succ_self s)).le) period.le
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) sideBound).trans ?_
    rw [mul_comm,← div_div]
    exact div_le_div_of_nonneg_right ratio period.le
  refine ⟨bound,fun k => squeeze_zero' (g:=fun s => Real.exp (-(S.scale s/2)))
    (Eventually.of_forall fun _ => by positivity) ?_ ?_⟩
  · filter_upwards [bound] with s hs
    refine (hs (k s)).trans (div_le_self (Real.exp_pos _).le ?_)
    exact_mod_cast (S.period (k s)).property
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (S.divergent.atTop_div_const (by norm_num: (0:ℝ)<2))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.block_power_over_side
