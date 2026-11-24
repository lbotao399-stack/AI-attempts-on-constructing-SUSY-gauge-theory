-- SPDX-License-Identifier: Apache-2.0
import SU2Dimension
import YM.Spec.Closed

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open RG Filter Next.Foundations
open scoped Topology

/-- Read the submitted uniform running estimate on any sequence of cutoffs
 and volume indices; subtract the single common reference value. -/
theorem su2_selected_running (A : History SUtwo) (h : A.Selected)
    (N p : ℕ → ℕ) (hN : ∀ m, m ≤ N m) :
    Tendsto (fun m => (A.β (N m) (p m) m - A.levels.clock.bar) / A.S.scale m)
      atTop (𝓝 (11 / (3 * Real.pi ^ 2))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.running (ε/2) (half_pos hε),
    A.S.divergent.eventually (eventually_gt_atTop 0)] with m he hs
  have hr := he (N m) (p m) (hN m)
  unfold Calendar.hatBeta at hr
  rw [su2_slope_constant] at hr
  rw [Real.dist_eq, div_sub', abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  · have heq : A.β (N m) (p m) m - A.levels.clock.bar -
        A.S.scale m * (11 / (3 * Real.pi ^ 2)) =
      A.β (N m) (p m) m - (A.levels.clock.bar +
        11 / (3 * Real.pi ^ 2) * A.S.scale m) := by ring
    rw [heq]
    exact lt_of_le_of_lt hr (mul_lt_mul_of_pos_right (half_lt_self hε) hs)
  · exact ne_of_gt hs

/-- The pure selected sequence has a nonvanishing normalized difference
 from the coefficient of the Wilson–Majorana one-loop calculation. -/
theorem su2_selected_excess (A : History SUtwo) (h : A.Selected)
    (N p : ℕ → ℕ) (hN : ∀ m, m ≤ N m) :
    Tendsto (fun m => (A.β (N m) (p m) m - A.levels.clock.bar) / A.S.scale m -
      3 / Real.pi ^ 2) atTop (𝓝 (2 / (3 * Real.pi ^ 2))) := by
  have heq : 11 / (3 * Real.pi ^ 2) - 3 / Real.pi ^ 2 = 2 / (3 * Real.pi ^ 2) := by
    ring
  rw [← heq]
  exact (su2_selected_running A h N p hN).sub_const _

/-- The bare finest-level coupling of the actual family carried by a Final,
 with an arbitrary (even cutoff-dependent) volume index. -/
theorem su2_final_running {C : Family SUtwo} {o : Extraction.Order} {S : Table C.book}
    (F : Spec.Final C o S) (p : ℕ → ℕ) :
    Tendsto (fun m => (C.beta m (p m) - C.path.levels.clock.bar) / C.S.scale m)
      atTop (𝓝 (11 / (3 * Real.pi ^ 2))) :=
  su2_selected_running C.path F.room.cutoff.wilson id p (fun _ => le_rfl)

end YM.OctoberReview
#print axioms YM.OctoberReview.su2_selected_running
#print axioms YM.OctoberReview.su2_selected_excess

#print axioms YM.OctoberReview.su2_final_running
