import Paper.Smooth

/-! Uniform complex neighborhood of the real Wilson band. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def rate : ℝ := 1023 / 1024

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_lt : rate < 1 := by norm_num [rate]

theorem at_shift {A Z : Op n} (h : Safe A) (d : ‖Z‖ ≤ 1 / 256) :
    ‖A + Z‖ ≤ 17 ∧ ‖slack (A + Z)‖ < rate := by
  have b : ‖A + Z‖ ≤ 17 := (norm_add_le _ _).trans (by linarith [h.bound])
  have e : (A + Z)^2 - A^2 = (A+Z)*Z + Z*A := by noncomm_ring
  have t : ‖(A + Z)^2 - A^2‖ ≤ 33 / 256 := by
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul b d (norm_nonneg _) (by norm_num)))
      ((norm_mul_le _ _).trans (mul_le_mul d h.bound (norm_nonneg _) (by norm_num)))).trans ?_)
    norm_num
  have r : slack (A + Z) = slack A - (1/256:ℝ) • ((A + Z)^2 - A^2) := by
    unfold slack
    rw [smul_sub]
    abel
  refine ⟨b, ?_⟩
  rw [r]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)]
  have g := h.good
  unfold rho at g
  unfold rate
  linarith

end
end TargetOverlapRow

#print axioms TargetOverlapRow.rate
#print axioms TargetOverlapRow.rate_pos
#print axioms TargetOverlapRow.rate_lt
#print axioms TargetOverlapRow.at_shift
