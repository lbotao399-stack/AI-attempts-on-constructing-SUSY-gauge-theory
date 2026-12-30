import Recon.Proof.TableSearch

/-!
# The node `Live`: the fields of two extreme weights are closed
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

theorem live_a : L2 9 3 (· == -2) = [((0, 1, 0, 0, 0), 3, 1, 0, 0, 3), ((0, 2, 0, 0, 1), 3, 0, 0, 0, 2)] := by decide +kernel
theorem live_b : L3 9 3 (· == -2) = [] := by decide +kernel
theorem live_c : L2 8 1 (· == 3) = [((0, 0, 1, 0, 0), 0, 0, 2, 0, 1)] := by decide +kernel
theorem live_d : L3 8 1 (· == 3) = [] := by decide +kernel

/-- **Fields that are closed.** -/
theorem live (so : Sorted) : Live := by
  refine ⟨fun x h hl hr => ?_, fun x h hl hr => ?_⟩
  · refine LinearMap.mem_ker.1 (table_lw so (by norm_num) h hr hl ?_ ?_)
    · rw [live_a]; simp only [List.forall_mem_cons, two_nu]
      exact ⟨Qb_tw (.inl rfl) (.inr rfl) _ _, Qb_tw (.inl rfl) (.inr rfl) _ _, by simp⟩
    · rw [live_b]; simp
  · refine LinearMap.mem_ker.1 (table_lw so (by norm_num) h hr hl ?_ ?_)
    · rw [live_c]; simp only [List.forall_mem_cons, two_nu]; exact ⟨Qb_tw (.inl rfl) (.inl rfl) _ _, by simp⟩
    · rw [live_d]; simp

example : Sorted → Live := live
end Recon.Free
#print axioms Recon.Free.live
