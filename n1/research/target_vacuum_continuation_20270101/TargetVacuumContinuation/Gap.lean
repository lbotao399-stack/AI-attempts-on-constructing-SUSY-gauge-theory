import TargetReconstruction.Twisted.Nonneg

/-! The sign of a Hermitian kernel cannot be unitary in the presence of a zero mode. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
theorem sign_away : ContinuousOn Real.sign ({0} : Set ℝ)ᶜ := by
  intro x hx
  have h : x ≠ 0 := hx
  rcases lt_or_gt_of_ne h with hn | hp
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (-1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with t ht
    exact Real.sign_of_neg ht
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with t ht
    exact Real.sign_of_pos ht

theorem kernel_ne {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : cfc Real.sign H ∈ unitary _) :
    (0 : ℝ) ∉ spectrum ℝ H := by
  have c : ContinuousOn Real.sign (spectrum ℝ H) := by
    by_contra bad
    rw [cfc_apply_of_not_continuousOn H bad] at u
    have := u.1
    simp at this
  intro hx
  have v := (cfc_unitary_iff Real.sign H h c).mp u 0 hx
  simp at v

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.sign_away
#print axioms TargetVacuumContinuation.kernel_ne
