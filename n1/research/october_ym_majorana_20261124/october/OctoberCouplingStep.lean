-- SPDX-License-Identifier: Apache-2.0
import OctoberRunningSecants
import YM.PertExtension.Running

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace OctoberRecovery
open YM Filter
open scoped Topology

private theorem scale_strict {G : Gauge} (C : Family G) : StrictMono C.S.scale := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [Schedule.scale_succ]
  have h : (1 : ℝ) < (C.S.block m).val := by
    exact_mod_cast (show 1 < (C.S.block m).val from lt_of_lt_of_le (by norm_num) (C.S.block_large m))
  linarith [Real.log_pos h]

/-- At an actual inverse spacing the submitted scale lookup returns the original level. -/
theorem ledger_at_mesh {G : Gauge} (C : Family G) (B : ℕ → ℝ) (m : ℕ) :
    PertExtension.Running.gLedger C B (C.S.a m)⁻¹ = (Real.sqrt (B m))⁻¹ := by
  have level : PertExtension.Running.choose C (C.S.a m)⁻¹ = m := by
    apply Nat.le_antisymm
    · apply Nat.find_min'
      exact le_rfl
    · by_contra! h
      exact (not_le_of_gt (scale_strict C h)) (PertExtension.Running.chosen C _)
  simp [PertExtension.Running.gLedger, level]

/-- Both endpoints, the finest cutoff and the torus may change with the window.
    Only the lower endpoint has to escape to the ultraviolet. -/
theorem finite_running_windows {G : Gauge} (C : Family G) (H : C.Makes)
    (drift : RG.Shoot.Drifting C.path.levels) (m n N p : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (ordered : ∀ k, m k < n k) (inside : ∀ k, n k ≤ N k) :
    Tendsto (fun k => (C.path.β (N k) (p k) (n k) - C.path.β (N k) (p k) (m k)) /
      (C.S.scale (n k) - C.S.scale (m k))) atTop (𝓝 G.slopeConstant) := by
  have stage : Tendsto (fun i => ((C.path.levels.clock.J (i+1) : ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp (C.path.levels.fits.deep.comp (tendsto_add_atTop_nat 1))))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(stage.comp hm).eventually (gt_mem_nhds hε)] with k hk
  have pos := sub_pos.mpr (scale_strict C (ordered k))
  have edge := finite_secant C.path H.wilson drift (ordered k).le (inside k) (p k)
  rw [Real.dist_eq, div_sub', abs_div, abs_of_pos pos, div_lt_iff₀ pos]
  · simpa only [mul_comm G.slopeConstant] using
      (edge.trans_lt (mul_lt_mul_of_pos_right ((min_le_right ..).trans_lt hk) pos))
  · exact pos.ne'

/-- Difference of the actual inverse-square-root couplings divided by the coarse coupling
cubed and the intervening logarithm of scale. The mesh and normalization are those
of the October construction. -/
theorem adjacent_coupling_limit {G : Gauge} (hG : G.Simple) (C : Family G) (H : C.Makes)
    (drift : RG.Shoot.Drifting C.path.levels) (f : Extraction.Order) (B : ℕ → ℝ)
    (limits : ∀ m, f.limits (fun _ => True) (fun N k => C.path.β N k m) (B m)) :
    Tendsto (fun m =>
      (PertExtension.Running.gLedger C B (C.S.a (m+1))⁻¹ -
       PertExtension.Running.gLedger C B (C.S.a m)⁻¹) /
      ((C.S.scale (m+1) - C.S.scale m) * (PertExtension.Running.gLedger C B (C.S.a m)⁻¹)^3))
      atTop (𝓝 (-(G.slopeConstant / 2))) := by
  obtain ⟨_, _, bound⟩ := extracted_secants C.path H.wilson hG drift f B limits
  have hB : PertExtension.Running.isLimit C f B := fun m => Extraction.Order.along (limits m)
  have pos (m : ℕ) : 0 < B m := by
    have band := (PertExtension.Running.band f C H hG hB m).1
    linarith only [band, C.path.levels.fits.delayed m]
  have slope := G.slopeConstant_pos hG
  have running := PertExtension.Running.discrete f C H hB
  rw [← PertExtension.Running.slope] at running
  have stage : Tendsto (fun m => ((C.path.levels.clock.J (m+1) : ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp (C.path.levels.fits.deep.comp (tendsto_add_atTop_nat 1))))
  have secant : Tendsto (fun m => (B (m+1) - B m) / (C.S.scale (m+1) - C.S.scale m))
      atTop (𝓝 G.slopeConstant) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [stage.eventually (gt_mem_nhds hε)] with m hm
    exact lt_of_le_of_lt ((bound m (m+1) (Nat.lt_succ_self m)).trans (min_le_right ..)) hm
  have step (m : ℕ) : 0 < C.S.scale (m+1) - C.S.scale m :=
    sub_pos.mpr (scale_strict C (Nat.lt_succ_self m))
  have small := ((secant.mul C.path.levels.fits.mesh).div running slope.ne').add_const 1
  rw [mul_zero, zero_div, zero_add] at small
  have ratio : Tendsto (fun m => B (m+1) / B m) atTop (𝓝 1) := by
    apply small.congr'
    filter_upwards [C.S.divergent.eventually (eventually_gt_atTop 0)] with m hm
    change ((B (m+1) - B m) / (C.S.scale (m+1) - C.S.scale m)) *
      (Real.log (C.S.block m).val / C.S.scale m) / (B m / C.S.scale m) + 1 = _
    have eq : Real.log (C.S.block m).val = C.S.scale (m+1) - C.S.scale m := by
      rw [Schedule.scale_succ]; ring
    rw [eq]
    field_simp [(step m).ne', hm.ne', (pos m).ne']
    ring
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp ratio
  rw [Real.sqrt_one] at root
  have result := secant.neg.div (root.mul (root.add_const 1)) (by norm_num)
  rw [show -G.slopeConstant / ((1 : ℝ) * (1+1)) = -(G.slopeConstant / 2) by ring] at result
  apply result.congr'
  filter_upwards with m
  simp only [Pi.div_apply, Function.comp_apply, ledger_at_mesh, Real.sqrt_div (pos (m+1)).le]
  let x := Real.sqrt (B m)
  let y := Real.sqrt (B (m+1))
  have hx : 0 < x := Real.sqrt_pos.mpr (pos m)
  have hy : 0 < y := Real.sqrt_pos.mpr (pos (m+1))
  have hxy : 0 < y/x + 1 := by positivity
  change -((B (m+1) - B m) / (C.S.scale (m+1) - C.S.scale m)) / ((y/x)*(y/x+1)) =
    (y⁻¹ - x⁻¹) / ((C.S.scale (m+1) - C.S.scale m) * (x⁻¹)^3)
  rw [show B m = x^2 from (Real.sq_sqrt (pos m).le).symm,
      show B (m+1) = y^2 from (Real.sq_sqrt (pos (m+1)).le).symm]
  field_simp [hx.ne', hy.ne', hxy.ne', (step m).ne']
  ring

end OctoberRecovery
#print axioms OctoberRecovery.finite_running_windows
#print axioms OctoberRecovery.ledger_at_mesh
#print axioms OctoberRecovery.adjacent_coupling_limit
