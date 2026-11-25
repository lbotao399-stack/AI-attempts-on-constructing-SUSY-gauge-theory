-- SPDX-License-Identifier: Apache-2.0
import YM.Shoot.Reach
import YM.Extraction.Inherited

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG Filter
open scoped Topology

private theorem log_block_pos {G : Gauge} (A : History G) (m : ℕ) :
    0 < Real.log (A.S.block m).val := by
  apply Real.log_pos
  exact_mod_cast (show 1 < (A.S.block m).val from lt_of_lt_of_le (by norm_num) (A.S.block_large m))

private theorem scale_increases {G : Gauge} (A : History G) : StrictMono A.S.scale := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [Schedule.scale_succ]
  linarith [log_block_pos A m]

/-- The one-step error is at most either of the two drift budgets. The error
    on an interval of scales is the sum of the signed one-step errors. -/
theorem finite_secant {G : Gauge} (A : History G) (h : A.Selected)
    (drift : Shoot.Drifting A.levels) {m n N : ℕ} (hmn : m ≤ n) (hn : n ≤ N) (p : ℕ) :
    |A.β N p n - A.β N p m - G.slopeConstant * (A.S.scale n - A.S.scale m)| ≤
      min (G.slopeConstant / 4) (((A.levels.clock.J (m+1) : ℝ)^2)⁻¹) *
        (A.S.scale n - A.S.scale m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hlog := log_block_pos A k
    have hJ : (A.levels.clock.J (m+1) : ℝ) ≤ A.levels.clock.J (k+1) := by
      exact_mod_cast A.levels.fits.mono (Nat.succ_le_succ hmk)
    have hpos : (0 : ℝ) < A.levels.clock.J (m+1) := by
      exact_mod_cast (show 0 < A.levels.clock.J (m+1) from lt_of_lt_of_le (by norm_num)
        (A.levels.clock.adm (m+1)))
    have hstage : ((A.levels.clock.J (k+1) : ℝ)^2)⁻¹ ≤ ((A.levels.clock.J (m+1) : ℝ)^2)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    have hmin := le_min (drift k) ((A.levels.fits.driftSmall k).trans hstage)
    have hstep := (h.steps N p k (by omega)).2.trans ((div_le_iff₀ hlog).mp hmin)
    have hprev := ih (by omega)
    rw [Schedule.scale_succ]
    calc
      _ = |(A.β N p (k+1) - A.β N p k - G.slopeConstant * Real.log (A.S.block k).val) +
              (A.β N p k - A.β N p m - G.slopeConstant * (A.S.scale k - A.S.scale m))| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hstep hprev) |>.trans_eq (by ring)

/-- The full fixed-period limits followed by the period limit retain the
    secant bound. Their exact common bottom value also passes to the limit. -/
theorem extracted_secants {G : Gauge} (A : History G) (h : A.Selected)
    (hg : G.Simple) (drift : Shoot.Drifting A.levels)
    (f : Extraction.Order) (B : ℕ → ℝ)
    (limits : ∀ m, f.limits (fun _ => True) (fun N p => A.β N p m) (B m)) :
    B 0 = A.levels.clock.bar ∧ StrictMono B ∧
      ∀ m n, m < n →
        |(B n - B m) / (A.S.scale n - A.S.scale m) - G.slopeConstant| ≤
          min (G.slopeConstant / 4) (((A.levels.clock.J (m+1) : ℝ)^2)⁻¹) := by
  have limit m := Extraction.Order.along (limits m)
  have bottom : B 0 = A.levels.clock.bar := tendsto_nhds_unique (limit 0)
    (tendsto_const_nhds.congr fun z => (h.reaches z.1 z.2).symm)
  have secant (m n : ℕ) (hmn : m < n) :
      |(B n - B m) / (A.S.scale n - A.S.scale m) - G.slopeConstant| ≤
        min (G.slopeConstant / 4) (((A.levels.clock.J (m+1) : ℝ)^2)⁻¹) := by
    have hl := (((limit n).sub (limit m)).sub_const
      (G.slopeConstant * (A.S.scale n - A.S.scale m))).abs
    have large : ∀ᶠ z : ℕ × ℕ in f.fuse, n ≤ z.1 := by
      rw [Extraction.Order.fused, Extraction.Order.late]
      exact Eventually.of_forall fun _ => f.mesh.cofinal.eventually (eventually_ge_atTop n)
    have bound := le_of_tendsto hl (large.mono fun z hz => finite_secant A h drift hmn.le hz z.2)
    have pos := sub_pos.mpr (scale_increases A hmn)
    rw [div_sub', abs_div, abs_of_pos pos, div_le_iff₀ pos]
    · simpa only [mul_comm G.slopeConstant] using bound
    · exact pos.ne'
  refine ⟨bottom, ?_, secant⟩
  intro m n hmn
  have hbound := (abs_le.mp ((secant m n hmn).trans (min_le_left ..))).1
  have hslope := Gauge.slopeConstant_pos hg
  have hquot : 0 < (B n - B m) / (A.S.scale n - A.S.scale m) := by linarith
  have hdiff := (div_pos_iff_of_pos_right (sub_pos.mpr (scale_increases A hmn))).mp hquot
  exact sub_pos.mp hdiff

end OctoberRecovery

#print axioms OctoberRecovery.finite_secant
#print axioms OctoberRecovery.extracted_secants
