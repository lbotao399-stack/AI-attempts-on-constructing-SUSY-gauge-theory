import StressReadings.Wall

/-! The calibration profiles are admissible in the original charge identity. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
theorem wall_profile (n : ℕ) : ChargeProfile 1 (2 * (n + 1 : ℝ)) (wall n) := by
  let R : ℝ := n + 1
  have hR : 0 < R := by unfold R; positivity
  have hc : HasCompactSupport (wall n) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (fixedProfile_compact (R := (n : ℝ) + 1) (by simp))
    intro x hx
    exact subset_tsupport _ (fun h => hx (by rw [wall_eval]; exact congrArg Complex.ofReal h))
  refine ⟨hc, deriv (hookStep 1), fun y => hookWall (R⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm y : Spatial)), ?_, ?_,
    hookStep_mass zero_lt_one, ?_⟩
  · intro x
    rw [wall_eval]
    change (((hookChi R).val x * (hookD 0 (hookTheta 1)).val x : ℝ) : ℂ) = _
    rw [hookChi_apply, hookD_theta, if_pos rfl, mul_comm]
    rfl
  · refine closure_minimal (fun t ht => ?_) isClosed_Icc
    change deriv (hookStep 1) t ≠ 0 at ht
    apply abs_le.mp
    exact le_of_not_gt fun h => ht (by
      rw [(hookStep_const zero_lt_one h).deriv_eq, deriv_const'])
  · intro y hy
    have e : ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm y : Spatial)‖ ^ 2 = ∑ i, y i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hR]
    change _ ≤ R * 2
    have hh : ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm y : Spatial)‖ ^ 2 ≤ (2 * R)^2 := e.le.trans hy
    nlinarith

/-- Necessity uses just the original charge law. -/
theorem wall_zero (hs : StressCharge T) (n : ℕ) (ν : Fin 4) (V : T.L)
    (h : Test) (hh : InDiamond n h) : defect T n ν V h = 0 := by
  unfold defect diff
  rw [map_sub, sub_eq_zero, ad_apply, ad_apply]
  exact hs ν V h (wall n) n 1 _ hh (by linarith) (wall_profile n)

theorem wall_diag_zero (F : Sector T) (hs : StressCharge F.theory)
    (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) (hh : InDiamond n h) (X : Combo T) :
    diagonal F n ν V h X = 0 := by
  unfold diagonal
  rw [wall_zero hs n ν V h hh, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right]

#print axioms StressReadings.wall_profile
#print axioms StressReadings.wall_zero
#print axioms StressReadings.wall_diag_zero

end StressReadings
