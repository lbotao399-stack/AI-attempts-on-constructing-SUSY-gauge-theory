-- SPDX-License-Identifier: Apache-2.0
import OctoberFourColumns
import OctoberThresholdRate
import YM.Planned.CALIBRATED_MIXED_HISTORY.Bridge

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Bid YM.SharpGram Filter
open scoped Topology

/-- The next-step relative change tends to zero uniformly in the cutoff,
    period and terminal label, including labels with zero transverse size. -/
theorem coreQuota_relative_steps {G : Gauge} (hG : G.Simple) {C : Family G} {W : Worth}
    (paid : TrueSteps C W) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (N p : ℕ) (x : C.label 4), C.ref 4 ≤ m → m < N →
      |coreQuota C 4 m N p x - coreQuota C 4 (m+1) N p x| ≤
        ε * coreQuota C 4 (m+1) N p x := by
  let A := C.path.levels
  have grow := Planned.CalibratedMixedHistory.Bridge.reach A
  have small : Tendsto (fun k => barunit (C.S.block k)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (y := (1:ℝ)/8) (by positivity)).comp grow)
    simpa only [barunit, puffs, Function.comp_def, zero_pow (by decide : 3 ≠ 0)] using h.pow 3
  have gentle := A.fits.mesh
  change Tendsto (fun k => Real.log ((C.S.block k).val : ℝ) / C.S.scale k) atTop (𝓝 0) at gentle
  have tail := (gentle.add small).eventually (gt_mem_nhds (by simpa only [add_zero] using hε))
  filter_upwards [tail, threshold_ratio_eventually hG A, C.S.divergent.eventually_gt_atTop 0]
    with m cost ratios scale
  intro N p x hr hm
  let q (k : ℕ) := coreQuota C 4 k N p x
  let r := (A.budget m).threshold / (A.budget (m+1)).threshold
  have qpos : 0 ≤ q (m+1) := Work.G08.size_nonneg ..
  have bound := (four_step hG paid m N p hr hm ((C.factory 4 N p).terminal.symm x)).2
  change |q m - r^2 * q (m+1)| ≤ barunit (C.S.block m) * q (m+1) at bound
  change 1 ≤ r^2 ∧ r^2 ≤ A.clock.hatBeta (m+1) / A.clock.hatBeta m at ratios
  let L : ℝ := (C.S.block m).val
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by
    change (1 : ℝ) ≤ ((C.S.block m).val : ℝ)
    exact_mod_cast (show 1 ≤ (C.S.block m).val from (C.S.block m).property))
  have bp : 0 < A.clock.hatBeta m := zero_lt_one.trans (A.fits.delayed m)
  have beta : A.clock.hatBeta (m+1) / A.clock.hatBeta m ≤ 1 + Real.log L / C.S.scale m := by
    apply (div_le_iff₀ bp).mpr
    have prod : (A.clock.hatBeta (m+1) - A.clock.hatBeta m) * C.S.scale m ≤
        Real.log L * A.clock.hatBeta m := by
      dsimp only [Calendar.hatBeta, L, A]
      rw [Schedule.scale_succ]
      nlinarith only [mul_nonneg C.path.levels.clock.bar_pos.le hl]
    have compare := (le_div_iff₀ scale).mpr prod
    rw [← div_mul_eq_mul_div] at compare
    rw [add_mul,one_mul]
    linarith only [compare]
  have lo := mul_le_mul_of_nonneg_right ratios.1 qpos
  have hi := mul_le_mul_of_nonneg_right (ratios.2.trans beta) qpos
  change Real.log L / C.S.scale m + barunit (C.S.block m) < ε at cost
  have total := mul_le_mul_of_nonneg_right cost.le qpos
  have positive := div_nonneg hl scale.le
  have posTerm := mul_nonneg positive qpos
  change |q m - q (m+1)| ≤ ε*q (m+1)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp bound).1,lo,total,posTerm],
    by linarith only [(abs_le.mp bound).2,hi,total]⟩

/-- On every sufficiently fine interval both directions of comparison cost
    at most an arbitrarily small power of the original spacing ratio. -/
theorem coreQuota_all_intervals {G : Gauge} (hG : G.Simple) {C : Family G} {W : Worth}
    (paid : TrueSteps C W) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (m n N p : ℕ) (x : C.label 4), m₀ ≤ m → C.ref 4 ≤ m →
      m ≤ n → n ≤ N →
      coreQuota C 4 m N p x ≤ (C.S.a m / C.S.a n)^ε * coreQuota C 4 n N p x ∧
      coreQuota C 4 n N p x ≤ (C.S.a m / C.S.a n)^ε * coreQuota C 4 m N p x := by
  have grows := (tendsto_rpow_atTop hε).comp (Planned.CalibratedMixedHistory.Bridge.reach C.path.levels)
  obtain ⟨m₀,late⟩ := eventually_atTop.mp ((coreQuota_relative_steps hG paid (1/2) (by norm_num)).and
    (grows.eventually_ge_atTop 2))
  refine ⟨m₀, fun m n N p x hm hr mn hn => ?_⟩
  let q (k : ℕ) := coreQuota C 4 k N p x
  have pos (k : ℕ) : 0 ≤ q k := Work.G08.size_nonneg ..
  have step (k : ℕ) (hk : m ≤ k) (hkn : k < n) :
      q k ≤ ((C.S.block k).val : ℝ)^ε * q (k+1) ∧
      q (k+1) ≤ ((C.S.block k).val : ℝ)^ε * q k := by
    obtain ⟨bound,large⟩ := late k (hm.trans hk)
    have error := abs_le.mp (bound N p x (hr.trans hk) (hkn.trans_le hn))
    change -(1/2 * q (k+1)) ≤ q k - q (k+1) ∧ q k - q (k+1) ≤ 1/2 * q (k+1) at error
    constructor
    · exact (by linarith only [error.2,pos (k+1)] : q k ≤ 2*q (k+1)).trans
        (mul_le_mul_of_nonneg_right large (pos _))
    · exact (by linarith only [error.1] : q (k+1) ≤ 2*q k).trans
        (mul_le_mul_of_nonneg_right large (pos _))
  have chain (i : ℕ) (hi : i ≤ n) (hmi : m ≤ i) :
      q i ≤ (C.S.a i / C.S.a n)^ε * q n ∧ q n ≤ (C.S.a i / C.S.a n)^ε * q i := by
    induction hi using Nat.decreasingInduction with
    | self => simp [(C.S.a_pos n).ne']
    | of_succ i hi ih =>
      obtain ⟨left,right⟩ := step i hmi hi
      obtain ⟨up,down⟩ := ih (hmi.trans (Nat.le_succ i))
      have hL : 0 < ((C.S.block i).val : ℝ) := by positivity
      have ratioPos := div_pos (C.S.a_pos (i+1)) (C.S.a_pos n)
      have prod : ((C.S.block i).val : ℝ)^ε * (C.S.a (i+1)/C.S.a n)^ε =
          (C.S.a i / C.S.a n)^ε := by
        rw [← Real.mul_rpow hL.le ratioPos.le, C.S.a_step i]
        congr 1
        field_simp [hL.ne', (C.S.a_pos n).ne']
      constructor
      · calc
          q i ≤ _ := left
          _ ≤ _ := mul_le_mul_of_nonneg_left up (Real.rpow_nonneg hL.le _)
          _ = _ := by rw [← mul_assoc,prod]
      · calc
          q n ≤ _ := down
          _ ≤ _ := mul_le_mul_of_nonneg_left right (Real.rpow_nonneg ratioPos.le _)
          _ = _ := by rw [← mul_assoc,mul_comm _ (((C.S.block i).val:ℝ)^ε),prod]
  exact chain m mn le_rfl

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.coreQuota_relative_steps
#print axioms OctoberRecovery.Sharp.coreQuota_all_intervals
