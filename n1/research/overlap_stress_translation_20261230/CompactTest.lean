import SpatialDistance

/-!
# The original diamond condition implies compact support
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem spatial_pos (x : E4) : 0 ≤ spaceSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_bound (x : E4) : ‖x‖ ≤ |x 0| + √(spaceSq x) := by
  have q : ‖x‖ ^ 2 = (x 0)^2 + spaceSq x := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [spaceSq,Real.norm_eq_abs]
  have eq := Real.sq_sqrt (spatial_pos x)
  nlinarith [mul_nonneg (abs_nonneg (x 0)) (Real.sqrt_nonneg (spaceSq x)),
    sq_abs (x 0),Real.sqrt_nonneg (spaceSq x),abs_nonneg (x 0),norm_nonneg x]

theorem compact_test {ρ : ℝ} {h : Test} (d : InDiamond ρ h) : HasCompactSupport h := by
  refine (isCompact_closedBall (0 : E4) ρ).of_isClosed_subset (isClosed_tsupport _) ?_
  exact fun x hx => Metric.mem_closedBall.mpr (by
    rw [dist_zero_right];exact (radius_bound x).trans (d x hx).le)

theorem radius_pos {ρ : ℝ} {h : Test} (d : InDiamond ρ h) (u : h ≠ 0) : 0 < ρ := by
  by_contra! z
  apply u
  ext x
  change h x = 0
  by_contra nz
  have b := d x (subset_closure (show x ∈ Function.support h from nz))
  linarith [abs_nonneg (x 0),Real.sqrt_nonneg (spaceSq x)]

#print axioms LocalStress.spatial_pos
#print axioms LocalStress.radius_bound
#print axioms LocalStress.compact_test
#print axioms LocalStress.radius_pos
end LocalStress
