-- SPDX-License-Identifier: Apache-2.0
import OctoberBareCouplingRecovery

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato Filter Finset Asymptotics
open scoped Topology BigOperators

/-- Vary the target coarse coupling over the full nearby interval, as well as
    the chosen successful trial, cutoff and physical volume. The integrated
    measurements on the common Wilson schedule still recover its bare input. -/
theorem tuned_bare_coupling {G : Gauge} {R : Run G} (T : Campaign R)
    (N p : ℕ → ℕ) (Z : ∀ q, Muse.Contest (N q) (p q) T.L)
    (i : ℕ → ℕ → G.ColorIndex) (k : ℕ → ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let total := fun q => ∑ s ∈ range (N q), fundedTransverseSlope R (i q s) s (k q s)
    Tendsto (fun q => -(total q) / ((Z q).trail (N q)).beta) atTop (𝓝 1) := by
  intro total
  let a := R.alloy.B.a
  let S := R.family.S
  let d (s : ℕ) := (a.params (s+1)).drift
  let f (s : ℕ) := Real.log (S.block s).val
  have logpos (s : ℕ) : 0 < f s := Real.log_pos (by exact_mod_cast
    (show 1 < (S.block s).val from lt_of_lt_of_le (by decide) (S.block_large s)))
  have logsum (n : ℕ) : ∑ s ∈ range n, f s = S.scale n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Schedule.scale_succ]
  have drift_nonneg (s : ℕ) : 0 ≤ d s := (abs_nonneg _).trans
    ((R.makes.wilson.steps (s+1) 0 s (Nat.lt_succ_self _)).2)
  have stage : Tendsto (fun s => ((a.clock.J (s+1) : ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n:=2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp (a.fits.deep.comp (tendsto_add_atTop_nat 1))))
  have rel : d =o[atTop] f := isLittleO_of_tendsto (fun s eqn => ((logpos s).ne' eqn).elim)
    (squeeze_zero (fun s => div_nonneg (drift_nonneg s) (logpos s).le) a.fits.driftSmall stage)
  have small : Tendsto (fun n => (∑ s ∈ range n, d s) / S.scale n) atTop (𝓝 0) := by
    have sums := (rel.sum_range (fun s => (logpos s).le)
      (by simpa only [logsum] using S.divergent)).tendsto_div_nhds_zero
    simpa only [logsum] using sums
  have bound (q m : ℕ) (hm : m ≤ N q) :
      |((Z q).trail m).beta - ((Z q).trail 0).beta - G.slopeConstant*S.scale m|
        ≤ ∑ s ∈ range m, d s := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := ((Z q).rises.persists m (Nat.zero_le _) hm).drift
      rw [Schedule.scale_succ,sum_range_succ]
      calc
        _ = |(((Z q).trail m).beta - ((Z q).trail 0).beta - G.slopeConstant * S.scale m) +
          (((Z q).trail (m+1)).beta - ((Z q).trail m).beta - G.slopeConstant * f m)| := by
          dsimp only [f]; congr 1; ring
        _ ≤ _ := (abs_add_le ..).trans (add_le_add (ih (by omega)) step)
  have grows : Tendsto (fun q => S.scale (N q)) atTop atTop := S.divergent.comp hN
  have targets : Tendsto (fun q => ((Z q).trail 0).beta / S.scale (N q)) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun q => (5/4*a.clock.bar) / S.scale (N q)) _ _
      (tendsto_const_nhds.div_atTop grows)
    · filter_upwards [grows.eventually_gt_atTop 0] with q pos
      have lower := (Z q).baseB.1
      simp only [FullVolume.low,Schedule.scale_zero,mul_zero,add_zero] at lower
      exact div_nonneg ((mul_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) a.clock.bar_pos.le).trans lower) pos.le
    · filter_upwards [grows.eventually_gt_atTop 0] with q pos
      have upper := (Z q).baseB.2
      simp only [FullVolume.high,Schedule.scale_zero,mul_zero,add_zero] at upper
      exact div_le_div_of_nonneg_right upper pos.le
  have error : Tendsto (fun q => (((Z q).trail (N q)).beta - ((Z q).trail 0).beta -
      G.slopeConstant * S.scale (N q)) / S.scale (N q)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (small.comp hN)
    filter_upwards [grows.eventually_gt_atTop 0] with q pos
    rw [Real.dist_0_eq_abs,abs_div,abs_of_pos pos]
    exact div_le_div_of_nonneg_right (bound q _ le_rfl) pos.le
  have beta : Tendsto (fun q => ((Z q).trail (N q)).beta / S.scale (N q))
      atTop (𝓝 G.slopeConstant) := by
    have lim := (error.add targets).add_const G.slopeConstant
    rw [zero_add,zero_add] at lim
    apply lim.congr'
    filter_upwards [grows.eventually_ne_atTop 0] with q nz
    field_simp [nz]
    ring
  have det := (cumulative_bare_coupling T.gains.SimpleR R N N p i k hN (fun _ => le_rfl)).1
  have nz := (Gauge.slopeConstant_pos T.gains.SimpleR).ne'
  have ratio := det.neg.div beta nz
  rw [neg_neg,div_self nz] at ratio
  apply ratio.congr'
  filter_upwards [grows.eventually_ne_atTop 0] with q pos
  change -(total q / S.scale (N q)) / (_ / S.scale (N q)) = _
  rw [← neg_div,div_div_div_cancel_right₀ pos]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.tuned_bare_coupling
