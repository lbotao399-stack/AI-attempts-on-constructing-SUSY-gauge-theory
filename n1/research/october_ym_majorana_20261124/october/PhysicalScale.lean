-- SPDX-License-Identifier: Apache-2.0
import PureRunning

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Filter Next.Foundations
open scoped Topology

/-- The finite lattice side uses the actual physical period and mesh. -/
theorem log_lattice_side (S : Schedule) (m p : ℕ) :
    Real.log ((S.side m p).val : ℝ) =
      Real.log ((S.period p).val : ℝ) + S.scale m := by
  have hp : (0 : ℝ) < ((S.period p).val : ℝ) := by exact_mod_cast (S.period p).property
  have hd : (0 : ℝ) < ((S.denominator m).val : ℝ) := by
    exact_mod_cast (S.denominator m).property
  simp only [Schedule.side, PNat.mul_coe, Nat.cast_mul, Real.log_mul hp.ne' hd.ne',
    Schedule.scale, Schedule.a, inv_inv]

/-- Express the accepted bare coupling in lattice side-length units when
the physical periods may themselves grow with the refinement. -/
theorem su2_running_by_side {C : Family SUtwo} {o : Extraction.Order} {S : Table C.book}
    (F : Spec.Final C o S) (p : ℕ → ℕ) (r : ℝ) (hr : 1 + r ≠ 0)
    (hvol : Tendsto (fun m => Real.log ((C.S.period (p m)).val : ℝ) / C.S.scale m)
      atTop (𝓝 r)) :
    Tendsto (fun m => C.beta m (p m) / Real.log ((C.S.side m (p m)).val : ℝ))
      atTop (𝓝 ((11 / (3 * Real.pi ^ 2)) / (1 + r))) := by
  have hb : Tendsto (fun m => C.path.levels.clock.bar / C.S.scale m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop C.S.divergent
  have hnum : Tendsto (fun m => C.beta m (p m) / C.S.scale m) atTop
      (𝓝 (11 / (3 * Real.pi ^ 2))) := by
    simpa only [← add_div, sub_add_cancel, add_zero] using (su2_final_running F p).add hb
  have hden : Tendsto (fun m => Real.log ((C.S.side m (p m)).val : ℝ) / C.S.scale m)
      atTop (𝓝 (1 + r)) := by
    apply (tendsto_const_nhds.add hvol).congr'
    filter_upwards [C.S.divergent.eventually (eventually_gt_atTop 0)] with m hm
    rw [log_lattice_side, add_div, div_self hm.ne', add_comm]
  apply (hnum.div hden hr).congr'
  filter_upwards [C.S.divergent.eventually (eventually_gt_atTop 0)] with m hm
  exact div_div_div_cancel_right₀ hm.ne' _ _

/-- Fixed physical volume is the full UV limit before the volume extraction. -/
theorem su2_fixed_volume_running_by_side {C : Family SUtwo} {o : Extraction.Order}
    {S : Table C.book} (F : Spec.Final C o S) (p : ℕ) :
    Tendsto (fun m => C.beta m p / Real.log ((C.S.side m p).val : ℝ))
      atTop (𝓝 (11 / (3 * Real.pi ^ 2))) := by
  simpa using su2_running_by_side F (fun _ => p) 0 (by norm_num)
    (tendsto_const_nhds.div_atTop C.S.divergent)

end YM.OctoberReview
#print axioms YM.OctoberReview.log_lattice_side
#print axioms YM.OctoberReview.su2_running_by_side
#print axioms YM.OctoberReview.su2_fixed_volume_running_by_side
