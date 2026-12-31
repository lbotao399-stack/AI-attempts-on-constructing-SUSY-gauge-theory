import TargetReconstruction.Energy.Real.Rows
import TargetReconstruction.Energy.Real.Fixed

/-!
Transfer the selection on anchored rows to the original model. Each fixed
period eventually agrees with its anchor along the same shifted cutoffs,
so the two limits and the energy bound all pass to the original family.
-/

namespace TargetReconstruction.Energy
open Filter Floor

theorem selectionReal : SelectionReal := by
  intro X h
  obtain ⟨G, N₀, good, g⟩ := RealRows.facts h
  obtain ⟨c, q, hc, hq, H, r, all⟩ := RealSlopes.real_fixed g
  refine ⟨fun j => c j + N₀, fun n => q n * X.k, fun _ _ l => Nat.add_lt_add_right (hc l) _,
    fun _ _ l => Nat.mul_lt_mul_of_pos_right (hq l) (RealRows.kpos h), fun n => H (q n), fun n => r (q n), ?_⟩
  have late := fun i => hc.tendsto_atTop.eventually (anchor_eventual good X.K i)
  refine all.mono ?_
  rintro δ ⟨hδ, seen, small, bounded⟩
  refine ⟨hδ, fun n => ?_, fun ε hε => ?_, bounded⟩
  · obtain ⟨pos, upper, vac, rat⟩ := seen (q n)
    refine ⟨⟨pos, vac.congr' ?_, rat.congr' ?_⟩, upper⟩ <;> filter_upwards [late (q n)] with j hj
    · simp only [Model.slope, rows, readRow, hj]
    · simp only [LatticeDag.Energy.Model.rat, Model.rat, Model.slope, rows, readRow, hj]
  · filter_upwards [small ε hε] with n hn
    filter_upwards [hn, late (q n)] with j hj ha
    simpa only [LatticeDag.Energy.Model.en, Model.en, Model.slope, rows, readRow, ha] using hj

end TargetReconstruction.Energy
