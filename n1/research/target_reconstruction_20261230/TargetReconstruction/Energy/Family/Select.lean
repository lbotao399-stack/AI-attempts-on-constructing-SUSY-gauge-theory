import TargetReconstruction.Energy.Family.Rows
import TargetReconstruction.Energy.Family.Transfer
import TargetReconstruction.Energy.Real.Fixed

/-! `SelectionFamily`: select on the anchored rows of the schedule `0`, then return to the original boxes, which agree with the anchored ones for all late cutoffs. -/

namespace TargetReconstruction.Energy
open Filter

/-- **Closed: one coupling and one pair of subsequences for the schedule `0` of a family.** -/
theorem selectionFamily : SelectionFamily := by
  intro X h
  obtain ⟨N₀, g⟩ := FamilyRows.facts h
  obtain ⟨M, A, c', D, s⟩ := g.slices
  obtain ⟨c, q, hc, hq, H, r, all⟩ := RealSlopes.real_fixed (s 0).real_data (g.positive 0)
  refine ⟨c, fun n => q n * X.k, hc, fun _ _ l => Nat.mul_lt_mul_of_pos_right (hq l) (FamilyRows.kpos h),
    fun n => H (q n), fun n => r (q n), ?_⟩
  have late (i : ℕ) : ∀ᶠ j in atTop, max (c j) (N₀ 0 i) = c j := hc.tendsto_atTop.eventually (FamilyRows.late (N₀ 0 i))
  refine all.mono ?_
  rintro δ ⟨hδ, seen, small, bounded⟩
  refine ⟨hδ, fun n => ?_, fun ε hε => ?_, bounded⟩
  · obtain ⟨pos, upper, vac, rat⟩ := seen (q n)
    refine ⟨⟨pos, vac.congr' ?_, rat.congr' ?_⟩, upper⟩ <;> filter_upwards [late (q n)] with j hj
    · simp only [Model.slope, Family.slice, Family.rows, hj]
    · simp only [LatticeDag.Energy.Model.rat, Model.rat, Model.slope, Family.slice, Family.rows, hj]
  · filter_upwards [small ε hε] with n hn
    filter_upwards [hn, late (q n)] with j hj ha
    simpa only [LatticeDag.Energy.Model.en, Model.en, Model.slope, Family.slice, Family.rows, ha] using hj

end TargetReconstruction.Energy
