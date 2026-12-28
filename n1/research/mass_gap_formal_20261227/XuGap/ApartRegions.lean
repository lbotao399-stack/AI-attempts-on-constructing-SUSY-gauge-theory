import XuGap.RestSpace
import XuGap.CenteredLocal
import XuGap.ContinuumDomain

/-!
# Spacelike bounds for the two local tests used in D.2

A fixed number of copies of the original radius suffices after the
time average. For the removal of zero transfer the second support
can be any fixed compact set.
-/
noncomputable section
open Set Filter Topology Metric
open scoped InnerProductSpace
namespace XuGap

theorem apart_mono {O V O' V' : Set Momentum} (h : apart O V) (a : O' ⊆ O) (b : V' ⊆ V) :
    apart O' V' := fun x hx y hy => h x (a hx) y (b hy)

theorem equal_time_balls {x y : Momentum} {r s : ℝ} (ht : x 0 = y 0)
    (hd : 3 * (r+s) < ‖x-y‖) : apart (closedBall x r) (closedBall y s) := by
  intro a ha b hb
  rw [mem_closedBall,dist_eq_norm] at ha hb
  have h : ‖(a-b)-(x-y)‖ ≤ r+s := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  have hu : |a 0 - b 0| ≤ r+s := by
    have hv := (PiLp.norm_apply_le ((a-b)-(x-y)) 0).trans h
    simpa [PiLp.sub_apply,ht] using hv
  have hl := norm_sub_norm_le (x-y) (a-b)
  rw [norm_sub_rev (x-y) (a-b)] at hl
  have he : 2 * |a 0 - b 0| < ‖a-b‖ := by linarith
  have hs := pow_lt_pow_left₀ he (by positivity) (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_abs] at hs
  nlinarith [sq_nonneg (a 0 - b 0)]

theorem spaceVector_norm (y : Spatial) : ‖spaceVector y‖ = ‖y‖ := by
  have h : ‖spaceVector y‖^2 = ‖y‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    change ‖(0:ℝ)‖^2 + _ = _
    rw [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
    rfl
  nlinarith [norm_nonneg (spaceVector y),norm_nonneg y]

theorem apart_translates {r : ℝ} (hr : 0 < r) (x : Momentum) {u v : Spatial}
    (h : 24 < ‖v-u‖) : apart
      (closedBall (r • (x + spaceVector u)) (4*r))
      (closedBall (r • (x + spaceVector v)) (4*r)) := by
  apply equal_time_balls
  · rfl
  · rw [← smul_sub,add_sub_add_left_eq_sub,← map_sub,norm_smul,spaceVector_norm,
      Real.norm_of_nonneg hr.le,norm_sub_rev]
    linarith [mul_lt_mul_of_pos_left h hr]

theorem apart_ray {r : ℝ} (hr : 0 < r) {K V : Set Momentum} (hK : IsCompact K)
    (hV : IsCompact V) : ∀ᶠ j : ℕ in atTop, ∀ x ∈ K,
    apart (closedBall (r • (spaceRay j+x)) (4*r)) V := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  obtain ⟨N,hN⟩ := hV.exists_bound_of_continuousOn (continuousOn_id (s := V))
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr
  filter_upwards [ht.eventually (eventually_gt_atTop (3 * (4*r+r*M+N)))] with j hj
  intro x hx
  apply apart_mono (equal_time_balls (x := r • spaceRay j) (y := 0)
    (r := 4*r+r*M) (s := N) (by simp [spaceRay]) ?_)
  · intro y hy
    rw [mem_closedBall] at hy ⊢
    have hh : dist (r • (spaceRay j+x)) (r • spaceRay j) ≤ r*M := by
      rw [dist_eq_norm,smul_add,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hM x hx) hr.le
    exact (dist_triangle _ _ _).trans (add_le_add hy hh)
  · exact fun y hy => mem_closedBall.mpr (by rw [dist_zero_right]; exact hN _ hy)
  · rw [sub_zero,norm_smul,Real.norm_of_nonneg hr.le]
    have h : (j:ℝ) ≤ ‖spaceRay j‖ := by
      simpa [spaceRay] using PiLp.norm_apply_le (spaceRay j) 1
    exact hj.trans_le (mul_le_mul_of_nonneg_left h hr.le)

#print axioms XuGap.apart_mono
#print axioms XuGap.equal_time_balls
#print axioms XuGap.spaceVector_norm
#print axioms XuGap.apart_translates
#print axioms XuGap.apart_ray

end XuGap
