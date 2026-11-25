-- SPDX-License-Identifier: Apache-2.0
import OctoberBareQuadraticSampling
import OctoberFundedPhysicalSlope

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Stationary YM.Stationary.Audience
open YM.Push.Uniform YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology

private theorem last_block_over_side (S : Schedule) (s k : ℕ) :
    ((S.block s).val:ℝ)/(S.side (s+1) k).val = Real.exp (-(S.scale s))/(S.period k).val := by
  have L : (0:ℝ) < (S.block s).val := by exact_mod_cast (S.block s).property
  have den : (0:ℝ) < (S.denominator s).val := by exact_mod_cast (S.denominator s).property
  simp only [Schedule.side,Schedule.denominator,PNat.mul_coe,Nat.cast_mul,Schedule.scale,
    Schedule.a,inv_inv,Real.exp_neg,Real.exp_log den]
  field_simp

/-- Exact cutoff and physical-period dependence of the squared-mesh estimate. -/
theorem block_eight_over_fine_square (S : Schedule) (s k : ℕ) :
    ((S.block s).val:ℝ)^8 / ((S.side (s+1) k).val:ℝ)^2 =
      ((S.block s).val:ℝ)^6 * Real.exp (-(2*S.scale s)) / ((S.period k).val:ℝ)^2 := by
  have decompose : ((S.block s).val:ℝ)^8/((S.side (s+1) k).val:ℝ)^2 =
      ((S.block s).val:ℝ)^6 * (((S.block s).val:ℝ)/(S.side (s+1) k).val)^2 := by ring
  rw [decompose,last_block_over_side,show -(2*S.scale s) = -S.scale s + -S.scale s by ring,Real.exp_add]
  ring

private theorem quadratic_calendar (S : Schedule) (hg : S.Gentle) :
    ∀ᶠ s in atTop, ∀ k, ((S.block s).val:ℝ)^8 / ((S.side (s+1) k).val:ℝ)^2 ≤
      Real.exp (-(3*S.scale s/2)) / ((S.period k).val:ℝ)^2 := by
  filter_upwards [(block_power_over_side S hg 7).1] with s hs
  intro k
  calc
    _ = (((S.block s).val:ℝ)^7/(S.side (s+1) k).val) *
        (((S.block s).val:ℝ)/(S.side (s+1) k).val) := by ring
    _ ≤ (Real.exp (-(S.scale s/2))/(S.period k).val) *
        (((S.block s).val:ℝ)/(S.side (s+1) k).val) := mul_le_mul_of_nonneg_right (hs k) (by positivity)
    _ = _ := by
      rw [last_block_over_side,show -(3*S.scale s/2) = -(S.scale s/2) + -S.scale s by ring,Real.exp_add]
      ring

/-- The original last-step measurement on every October run and every choice
    of colors has quadratic finite-side error. Both the prefactor and the
    eventual cutoff are independent of the physical period. -/
theorem physical_period_determinant_quadratic (G : Gauge) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Run G) (i : ℕ → G.ColorIndex),
      let S := R.family.S
      ∃ α : ℕ → ℝ,
      (∀ s k, |fundedTransverseSlope R (i s) s k - α s| ≤
        D * (((S.block s).val:ℝ)^8 / ((S.side (s+1) k).val:ℝ)^2)) ∧
      (∀ s, Tendsto (fundedTransverseSlope R (i s) s) atTop (𝓝 (α s))) ∧
      ∀ᶠ s in atTop, ∀ k, |fundedTransverseSlope R (i s) s k - α s| ≤
        D * (Real.exp (-(3*S.scale s/2)) / ((S.period k).val:ℝ)^2) := by
  obtain ⟨H,D,_,hD,grid⟩ := bare_wilson_quadratic_sampling G
  refine ⟨D,hD,?_⟩
  intro R i S
  let α (s : ℕ) := alphaPay (i s) (profitable (amena (inch (S.block s)) G H.cast))
  have price (s k : ℕ) : |fundedTransverseSlope R (i s) s k-α s| ≤
      D * (((S.block s).val:ℝ)^8/((S.side (s+1) k).val:ℝ)^2) := by
    let n := S.side (s+1) k
    let μ := inch (S.block s)
    have side := Nat.le_of_dvd n.property (S.side_four (s+1) k)
    have finite := grid n _ _ (R.alloy.B.support.peak (s+1) k) μ (inch_pos _) (inch_le _) (i s) side
    apply finite.trans_eq
    dsimp only [μ,inch,n]
    rw [inv_pow,div_mul_eq_div_div,div_inv_eq_mul]
    ring
  refine ⟨α,price,?_,?_⟩
  · intro s
    apply tendsto_iff_dist_tendsto_zero.mpr
    have sides : Tendsto (fun k => ((S.side (s+1) k).val:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (RG08.Flat.mesh_sides S (s+1))
    have grows : Tendsto (fun k => ((S.side (s+1) k).val:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp sides
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq ..).trans_le (price s k))
      (by simpa only [mul_zero] using (tendsto_const_nhds.div_atTop grows).const_mul D)
  · filter_upwards [quadratic_calendar S R.family.path.levels.fits.mesh] with s small
    exact fun k => (price s k).trans (mul_le_mul_of_nonneg_left (small k) hD.le)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.block_eight_over_fine_square
#print axioms OctoberRecovery.Stationary.physical_period_determinant_quadratic
