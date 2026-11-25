-- SPDX-License-Identifier: Apache-2.0
import OctoberFundedQuadratic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology BigOperators

/-- The infinite series of absolute finite-volume errors tends to zero at the
    inverse square of the physical period. The constant is common to all
    colors and all later choices of period for the fixed run. -/
theorem determinant_volume_limit {G : Gauge} (R : Run G) :
    let S := R.family.S
    ∃ E : ℝ, 0 ≤ E ∧ ∀ i : ℕ → G.ColorIndex, ∃ α : ℕ → ℝ,
      (∀ s, Tendsto (fundedTransverseSlope R (i s) s) atTop (𝓝 (α s))) ∧
      (∀ p (k : ℕ → ℕ), (∀ s, p ≤ k s) →
        Summable (fun s => |fundedTransverseSlope R (i s) s (k s) - α s|) ∧
        (∑' s, |fundedTransverseSlope R (i s) s (k s) - α s|) ≤ E / ((S.period p).val:ℝ)^2) ∧
      Tendsto (fun p => ∑' s, |fundedTransverseSlope R (i s) s p - α s|) atTop (𝓝 0) := by
  intro S
  obtain ⟨D,hD,physical⟩ := physical_period_determinant_quadratic G
  let w (s : ℕ) := ((S.block s).val:ℝ)^6 * Real.exp (-(2*S.scale s))
  have wpos (s : ℕ) : 0 ≤ w s := by dsimp [w]; positivity
  let cost (s k : ℕ) := ((S.block s).val:ℝ)^8 / (S.side (s+1) k).val
  have cpos (s k : ℕ) : 0 ≤ cost s k := by dsimp [cost]; positivity
  have eventual : ∀ᶠ s in atTop, ∀ k : ℕ, |cost s k - 0| ≤
      1 * (Real.exp (-(S.scale s/2)) / (S.period k).val) := by
    simpa only [sub_zero,abs_of_nonneg (cpos _ _),one_mul,cost] using
      (block_power_over_side S R.family.path.levels.fits.mesh 8).1
  have finiteCost : Summable (fun s => cost s 0) := by
    simpa only [sub_zero,abs_of_nonneg (cpos _ _)] using
      (physical_period_absolute_tails S cost (fun _ => 0) zero_le_one eventual).1 (fun _ => 0)
  have finite : Summable w := by
    apply (finiteCost.mul_left (((S.period 0).val:ℝ)^2)).of_nonneg_of_le wpos
    intro s
    let n : ℝ := (S.side (s+1) 0).val
    have large : 1 ≤ n := by
      change (1:ℝ) ≤ ((S.side (s+1) 0).val:ℝ)
      exact_mod_cast (show 1 ≤ (S.side (s+1) 0).val from (S.side (s+1) 0).property)
    have positive : 0 < ((S.period 0).val:ℝ)^2 := by positivity
    have identity := block_eight_over_fine_square S s 0
    change _ / n^2 = w s / _ at identity
    rw [mul_comm,← div_le_iff₀ positive,← identity]
    exact div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le large)
      (by nlinarith [mul_nonneg (zero_le_one.trans large) (sub_nonneg.mpr large)] : n ≤ n^2)
  let E := D * ∑' s, w s
  refine ⟨E,mul_nonneg hD.le (tsum_nonneg wpos),?_⟩
  intro i
  obtain ⟨α,grid,rows,_⟩ := physical R i
  have all (p) (k : ℕ → ℕ) (floor : ∀ s, p ≤ k s) :
      Summable (fun s => |fundedTransverseSlope R (i s) s (k s) - α s|) ∧
      (∑' s, |fundedTransverseSlope R (i s) s (k s) - α s|) ≤ E / ((S.period p).val:ℝ)^2 := by
    have cost' := (finite.mul_left D).mul_right ((((S.period p).val:ℝ)^2)⁻¹)
    have bound (s : ℕ) : |fundedTransverseSlope R (i s) s (k s) - α s| ≤
        (D*w s)*(((S.period p).val:ℝ)^2)⁻¹ := by
      calc
        _ ≤ _ := grid s (k s)
        _ = (D*w s)/((S.period (k s)).val:ℝ)^2 := by rw [block_eight_over_fine_square]; dsimp only [w]; ring
        _ ≤ (D*w s)/((S.period p).val:ℝ)^2 := by
          apply div_le_div_of_nonneg_left (mul_nonneg hD.le (wpos s)) (by positivity)
          have mono : ((S.period p).val:ℝ) ≤ (S.period (k s)).val := by
            exact_mod_cast S.period_strict.monotone (floor s)
          gcongr
        _ = _ := div_eq_mul_inv _ _
    have summable := cost'.of_nonneg_of_le (fun s => abs_nonneg _) bound
    refine ⟨summable,(summable.tsum_le_tsum bound cost').trans_eq ?_⟩
    rw [tsum_mul_right,tsum_mul_left,div_eq_mul_inv]
  refine ⟨α,rows,all,?_⟩
  have grow : Tendsto (fun p => ((S.period p).val:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp S.period_strict.tendsto_atTop)
  exact squeeze_zero (fun _ => tsum_nonneg (fun _ => abs_nonneg _))
    (fun p => (all p (fun _ => p) (fun _ => le_rfl)).2) (grow.const_div_atTop E)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.determinant_volume_limit
