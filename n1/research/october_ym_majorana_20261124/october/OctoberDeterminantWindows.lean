-- SPDX-License-Identifier: Apache-2.0
import OctoberFundedPhysicalSlope

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG YM.PhysicalNext.Repeat.Legato Filter Finset
open scoped Topology BigOperators

private theorem uniform_of_diagonals {ι : Type*} (f : ℕ → ι → ℝ) (a : ℝ)
    (converges : ∀ i : ℕ → ι, Tendsto (fun s => f s (i s)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, dist (f s i) a < ε := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl empty => exact Eventually.of_forall fun _ i => isEmptyElim i
  | inr nonempty =>
    let i (s : ℕ) := if bad : ∃ j, ε ≤ dist (f s j) a then bad.choose else Classical.choice nonempty
    filter_upwards [Metric.tendsto_nhds.mp (converges i) ε hε] with s hs
    intro j
    by_contra! wrong
    have bad : ∃ j, ε ≤ dist (f s j) a := ⟨j,wrong⟩
    exact (not_lt_of_ge bad.choose_spec) (by simpa only [i,dif_pos bad] using hs)

/-- Uniform control of the sum of measured finest-step determinants on every
    ultraviolet interval, compared with the inverse-coupling increment at any
    common finer cutoff. Period and color may vary independently on each step. -/
theorem funded_determinant_windows {G : Gauge} (h : G.Simple) {b : ℝ} (hb : 0 < b)
    (m n N p : ℕ → ℕ) (i : ℕ → ℕ → G.ColorIndex) (k : ℕ → ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (ordered : ∀ q, m q < n q) (inside : ∀ q, n q ≤ N q) :
    let R := Independent.fundedRun h hb
    let C := R.family
    let total := fun q => ∑ s ∈ Ico (m q) (n q), fundedTransverseSlope R (i q s) s (k q s)
    Tendsto (fun q => total q / (C.S.scale (n q) - C.S.scale (m q)))
      atTop (𝓝 (-G.slopeConstant)) ∧
    Tendsto (fun q => (C.path.β (N q) (p q) (n q) - C.path.β (N q) (p q) (m q) + total q) /
      (C.S.scale (n q) - C.S.scale (m q))) atTop (𝓝 0) := by
  intro R C total
  have logpos (s : ℕ) : 0 < Real.log (C.S.block s).val := Real.log_pos (by
    exact_mod_cast (show 1 < (C.S.block s).val from lt_of_lt_of_le (by decide) (C.S.block_large s)))
  have strict : StrictMono C.S.scale := strictMono_nat_of_lt_succ fun s => by
    rw [Schedule.scale_succ]; linarith [logpos s]
  have detLimit : Tendsto (fun q => total q / (C.S.scale (n q) - C.S.scale (m q)))
      atTop (𝓝 (-G.slopeConstant)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let f (s : ℕ) (z : G.ColorIndex × ℕ) :=
      fundedTransverseSlope R z.1 s z.2 / Real.log (C.S.block s).val
    have all (z : ℕ → G.ColorIndex × ℕ) : Tendsto (fun s => f s (z s)) atTop (𝓝 (-G.slopeConstant)) :=
      (funded_all_periods_slope h hb (fun s => (z s).1) (fun s => (z s).2)).1
    obtain ⟨s₀,uniform⟩ := eventually_atTop.mp (uniform_of_diagonals f _ all (half_pos hε))
    filter_upwards [hm.eventually_ge_atTop s₀] with q hq
    let read (s : ℕ) := fundedTransverseSlope R (i q s) s (k q s)
    have window (u : ℕ) (hu : m q ≤ u) :
        |(∑ s ∈ Ico (m q) u, read s) - (-G.slopeConstant) * (C.S.scale u - C.S.scale (m q))| ≤
          (ε/2) * (C.S.scale u - C.S.scale (m q)) := by
      induction u, hu using Nat.le_induction with
      | base => simp
      | succ s hs ih =>
        have one := (uniform s (hq.trans hs) (i q s,k q s)).le
        change dist (read s/Real.log (C.S.block s).val) (-G.slopeConstant) ≤ ε/2 at one
        rw [Real.dist_eq,div_sub' (by exact (logpos s).ne'),abs_div,abs_of_pos (logpos s),
          div_le_iff₀ (logpos s),mul_comm (Real.log _) (-G.slopeConstant)] at one
        rw [sum_Ico_succ_top hs,Schedule.scale_succ]
        calc
          _ = |((∑ t ∈ Ico (m q) s, read t) - (-G.slopeConstant) * (C.S.scale s-C.S.scale (m q))) +
            (read s - (-G.slopeConstant) * Real.log (C.S.block s).val)| := by congr 1; ring
          _ ≤ _ := (abs_add_le ..).trans (add_le_add ih one) |>.trans_eq (by ring)
    have pos := sub_pos.mpr (strict (ordered q))
    rw [Real.dist_eq,div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos,mul_comm (C.S.scale (n q) - C.S.scale (m q)) (-G.slopeConstant)]
    exact (window _ (ordered q).le).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) pos)
  refine ⟨detLimit,?_⟩
  have inverse := finite_running_windows C R.makes (Shoot.Drifting.pay R.alloy.B.valid)
    m n N p hm ordered inside
  simpa only [add_div,add_neg_cancel] using inverse.add detLimit

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.funded_determinant_windows
