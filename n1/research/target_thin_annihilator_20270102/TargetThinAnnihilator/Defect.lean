import TargetThinAnnihilator.Crossing

/-! The correction is supported on the marked coordinates and enjoys the original overlap locality without a prefactor in the number of slots. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
def defect (w : List α) (U : Links N) : FieldOp N :=
  mask (balls t x) w (charge N * dirac U) - charge N * dirac U

def marked (w : List α) := (region (balls t x) w).toFinset

theorem live_edge {r : ℕ} (hr : 0 < r) {w : List α}
    (hw : w.Pairwise (clearance t x r)) {U : Links N}
    {i j : Component N} (he : defect t x w U i j ≠ 0) :
    r ≤ distance i.1 j.1 ∧ i ∈ marked t x w ∧ j ∈ marked t x w ∧
    defect t x w U i j = -(charge N * dirac U) i j := by
  simp only [defect, Matrix.sub_apply, mask_entry] at he ⊢
  split at he
  next h => exact (he (sub_self _)).elim
  next h =>
    obtain ⟨hd,hi,hj⟩ := rejected t x hr hw (lt_of_not_ge h)
    exact ⟨hd, List.mem_toFinset.mpr hi, List.mem_toFinset.mpr hj,
      by rw [if_neg h, zero_sub]⟩

theorem defect_bound (hc : IsCutoff c) {r : ℕ} (hr : 0 < r) {w : List α}
    (hw : w.Pairwise (clearance t x r)) (U : Links N) (hu : wilsonWeight β c U ≠ 0)
    (i j : Component N) : ‖defect t x w U i j‖ ≤ penalty r := by
  by_cases he : defect t x w U i j = 0
  · rw [he, norm_zero]
    exact penalty_nonneg r
  obtain ⟨hd,_,_,heq⟩ := live_edge t x hr hw he
  rw [heq, norm_neg]
  exact (kernel_decay hc U hu i j).trans (penalty_anti hd)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.defect
#print axioms TargetThinAnnihilator.marked
#print axioms TargetThinAnnihilator.live_edge
#print axioms TargetThinAnnihilator.defect_bound
