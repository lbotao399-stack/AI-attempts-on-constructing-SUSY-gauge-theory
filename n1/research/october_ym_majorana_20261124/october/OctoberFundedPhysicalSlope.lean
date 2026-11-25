-- SPDX-License-Identifier: Apache-2.0
import OctoberFundedDeterminant
import OctoberBareSeventhPower
import OctoberPhysicalPeriod
import OctoberPhysicalPeriodTails

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG YM.Lattice YM.Precision YM.Stationary YM.Stationary.Audience
open YM.Push.Uniform YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology

/-- The three Fourier modes of the last-step determinant on its own physical torus. -/
def fundedTransverseSlope {G : Gauge} (R : Run G) (i : G.ColorIndex) (s k : ℕ) : ℝ :=
  let n := R.family.S.side (s+1) k
  let P := PoleTest (n:=n) (R.alloy.B.a.params (s+1)).clip
    (R.alloy.B.kin.path (s+1) (s+1)) (inch (R.family.S.block s))
  ((transverseMode P i 2 - 2*transverseMode P i 1 + transverseMode P i 0) /
    ((2*Real.pi/n.val : ℝ):ℂ)^2).re

/-- A single cell-integral coefficient controls all physical periods at each
    cutoff. The height and width are fixed by the original Wilson vertices. -/
theorem physical_period_determinant (G : Gauge) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Run G) (i : ℕ → G.ColorIndex),
      let S := R.family.S
      ∃ α : ℕ → ℝ,
      (∀ s k, |fundedTransverseSlope R (i s) s k - α s| ≤
        D * (((S.block s).val:ℝ)^7 / (S.side (s+1) k).val)) ∧
      (∀ s, Tendsto (fundedTransverseSlope R (i s) s) atTop (𝓝 (α s))) ∧
      (∀ᶠ s in atTop, ∀ k, |fundedTransverseSlope R (i s) s k - α s| ≤
        D * (Real.exp (-(S.scale s/2)) / (S.period k).val)) ∧
      ∀ k : ℕ → ℕ, Tendsto (fun s => fundedTransverseSlope R (i s) s (k s) - α s)
        atTop (𝓝 0) := by
  obtain ⟨H,D,_,hD,grid⟩ := bare_wilson_seventh_power G
  refine ⟨D,hD,?_⟩
  intro R i S
  let α (s : ℕ) := alphaPay (i s) (profitable (amena (inch (S.block s)) G H.cast))
  have price (s k : ℕ) : |fundedTransverseSlope R (i s) s k - α s| ≤
      D * (((S.block s).val:ℝ)^7 / (S.side (s+1) k).val) := by
    let n := S.side (s+1) k
    let μ := inch (S.block s)
    have side := Nat.le_of_dvd n.property (S.side_four (s+1) k)
    have finite := grid n _ _ (R.alloy.B.support.peak (s+1) k) μ (inch_pos _) (inch_le _) (i s) side
    apply finite.trans_eq
    dsimp only [μ,inch,n]
    rw [inv_pow,div_mul_eq_div_div,div_inv_eq_mul]
    ring
  have schedule := block_power_over_side S R.family.path.levels.fits.mesh 7
  refine ⟨α,price,?_,?_,?_⟩
  · intro s
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun k => ((S.side (s+1) k).val:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (RG08.Flat.mesh_sides S (s+1))
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq ..).trans_le (price s k))
      (by simpa only [mul_zero] using
        (tendsto_const_nhds.div_atTop ht).const_mul D)
  · filter_upwards [schedule.1] with s small
    exact fun k => (price s k).trans (mul_le_mul_of_nonneg_left (small k) hD.le)
  · intro k
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_0_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun s => price s (k s))
      (by simpa only [mul_zero] using (schedule.2 k).const_mul D)

/-- On the selected October run the original three-mode measurement has the
    same logarithmic slope at every fixed or varying physical period. -/
theorem funded_all_periods_slope {G : Gauge} (h : G.Simple) {b : ℝ} (hb : 0 < b)
    (i : ℕ → G.ColorIndex) :
    let R := Independent.fundedRun h hb
    let C := R.family
    ∀ k : ℕ → ℕ,
      Tendsto (fun s => fundedTransverseSlope R (i s) s (k s) / Real.log (C.S.block s).val)
        atTop (𝓝 (-G.slopeConstant)) ∧
      Tendsto (fun s => (C.path.β (s+1) (k s) (s+1) - C.path.β (s+1) (k s) s +
        fundedTransverseSlope R (i s) s (k s)) / Real.log (C.S.block s).val) atTop (𝓝 0) ∧
      Tendsto (fun s => fundedTransverseSlope R (i s) s (k s) / R.alloy.B.kin.alpha (s+1) s)
        atTop (𝓝 1) := by
  intro R C k
  obtain ⟨_,_,physical⟩ := physical_period_determinant G
  obtain ⟨α,_,row,_,every⟩ := physical R i
  obtain ⟨γ,rows,limit,_⟩ := funded_determinant_running h hb i
  have same (s : ℕ) : α s = γ s := tendsto_nhds_unique (row s) (rows s)
  have grows : Tendsto (fun s => Real.log (C.S.block s).val) atTop atTop :=
    Real.tendsto_log_atTop.comp (Planned.CalibratedMixedHistory.Bridge.reach C.path.levels)
  change Tendsto (fun s => γ s / Real.log (C.S.block s).val) atTop (𝓝 (-G.slopeConstant)) at limit
  have error := (every k).div_atTop grows
  have detLimit : Tendsto (fun s => fundedTransverseSlope R (i s) s (k s) /
      Real.log (C.S.block s).val) atTop (𝓝 (-G.slopeConstant)) := by
    simpa only [same,sub_div,sub_add_cancel,zero_add] using error.add limit
  have cost := finite_running_windows C R.makes (Shoot.Drifting.pay R.alloy.B.valid) id
    (fun s => s+1) (fun s => s+1) k tendsto_id (fun _ => Nat.lt_succ_self _) (fun _ => le_rfl)
  have gap (s : ℕ) : C.S.scale (s+1) - C.S.scale s = Real.log (C.S.block s).val := by
    rw [Schedule.scale_succ]; ring
  simp only [id_eq,gap] at cost
  refine ⟨detLimit,by simpa only [add_div,add_neg_cancel] using cost.add detLimit,?_⟩
  have internal : Tendsto (fun s => (R.alloy.B.kin.alpha (s+1) s +
      (C.path.β (s+1) (k s) (s+1) - C.path.β (s+1) (k s) s)) /
        Real.log (C.S.block s).val) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (g:=fun s => (1:ℝ)/Real.log (C.S.block s).val)
      (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_const_nhds.div_atTop grows)
    filter_upwards [grows.eventually_gt_atTop 0] with s pos
    rw [Real.dist_0_eq_abs,abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    have move := (R.T.moves (s+1) s (k s) (Nat.lt_succ_self s)).δ
    change |C.path.β (s+1) (k s) s - C.path.β (s+1) (k s) (s+1) -
      R.alloy.B.kin.alpha (s+1) s| ≤ 1 at move
    calc
      _ = |-(C.path.β (s+1) (k s) s - C.path.β (s+1) (k s) (s+1) -
            R.alloy.B.kin.alpha (s+1) s)| := by congr 1; ring
      _ ≤ 1 := (abs_neg _).trans_le move
  have funded : Tendsto (fun s => R.alloy.B.kin.alpha (s+1) s / Real.log (C.S.block s).val)
      atTop (𝓝 (-G.slopeConstant)) := by
    simpa only [add_div,add_sub_cancel_right,zero_sub] using internal.sub cost
  have nz : -G.slopeConstant ≠ 0 := neg_ne_zero.mpr (Gauge.slopeConstant_pos h).ne'
  have ratio := detLimit.div funded nz
  rw [div_self nz] at ratio
  apply ratio.congr'
  filter_upwards [grows.eventually_ne_atTop (0:ℝ)] with s logNe
  exact div_div_div_cancel_right₀ logNe _ _

/-- Absolute accumulation of the actual finite-volume determinant errors.
    One starting cutoff applies to every sequence of periods. -/
theorem funded_period_tails (G : Gauge) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Run G) (i : ℕ → G.ColorIndex),
      let S := R.family.S
      ∃ α : ℕ → ℝ,
        (∀ s, Tendsto (fundedTransverseSlope R (i s) s) atTop (𝓝 (α s))) ∧
        (∀ k : ℕ → ℕ, Summable (fun s => |fundedTransverseSlope R (i s) s (k s) - α s|)) ∧
        ∀ᶠ s in atTop, ∀ (k : ℕ → ℕ) (P : ℝ), 0 < P → (∀ t, P ≤ (S.period (k t)).val) →
          (∑' t, |fundedTransverseSlope R (i (s+t)) (s+t) (k t) - α (s+t)|) ≤
            D / Real.sqrt (S.denominator s).val / (1-(Real.sqrt 3)⁻¹) / P := by
  obtain ⟨D,pos,physical⟩ := physical_period_determinant G
  refine ⟨D,pos,?_⟩
  intro R i S
  obtain ⟨α,_,row,price,_⟩ := physical R i
  exact ⟨α,row,physical_period_absolute_tails S _ α pos.le price⟩

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.physical_period_determinant
#print axioms OctoberRecovery.Stationary.funded_all_periods_slope
#print axioms OctoberRecovery.Stationary.funded_period_tails
