import ChargeLimit.DiskCap

/-! Remove an interior zero by a scaled divided difference. The
gap between the two radii pays for the division on the outer circle. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}
open InnerProductSpace

def remove (R : ℝ) (w : ℂ) (f : ℂ → ℂ) (z : ℂ) := ((5*R:ℝ) : ℂ) * dslope f w z

lemma remove_norm (hr : 0 < R) (hf : f w = 0) (hz : z ≠ w) :
    ‖remove R w f z‖ = 5*R * ‖f z‖ / ‖z-w‖ := by
  rw [remove,dslope_of_ne _ hz,slope_def_field,hf,sub_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_div,mul_div_assoc]

namespace Cap
variable (h : Cap c R M f) (hw : w ∈ closedBall c (4*R)) (hf : f w = 0)
include h hw hf

lemma center_gain : (5/4:ℝ) * ‖f c‖ ≤ ‖remove R w f c‖ := by
  have hn : c ≠ w := fun he => h.center (he.symm ▸ hf)
  rw [remove_norm h.radius hf hn,le_div_iff₀ (norm_sub_pos_iff.mpr hn),norm_sub_rev]
  have ht := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) (norm_nonneg (f c))
  linarith only [ht]

lemma lower_cost : loss M (remove R w f) c + gain ≤ loss M f c := by
  have hp := norm_pos_iff.mpr h.center
  have he := Real.log_le_log (mul_pos (by norm_num) hp) (h.center_gain hw hf)
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  unfold loss gain
  linarith

lemma remove_cap : Cap c R M (remove R w f) := by
  have hr := h.radius
  have hd : DifferentiableOn ℂ (remove R w f) (closedBall c (9*R)) :=
    (differentiableOn_const _).mul ((Complex.differentiableOn_dslope
      (mem_of_superset (isOpen_ball.mem_nhds (h.inner hw)) ball_subset_closedBall)).mpr h.analytic)
  refine ⟨hr,hd,fun z hz => ?_,norm_pos_iff.mp
      ((mul_pos (by norm_num) (norm_pos_iff.mpr h.center)).trans_le (h.center_gain hw hf))⟩
  have hp : 0 < 9*R := by positivity
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (Subset.refl _)) ?_ (by rwa [closure_ball c hp.ne'])
  rw [frontier_ball c hp.ne']
  intro y hy
  have ha : 5*R ≤ ‖y-w‖ := by
    have hl := norm_sub_norm_le (y-c) (w-c)
    rw [mem_sphere_iff_norm.mp hy,sub_sub_sub_cancel_right] at hl
    linarith only [hl,mem_closedBall_iff_norm.mp hw]
  have hn : 0 < ‖y-w‖ := lt_of_lt_of_le (by positivity) ha
  rw [remove_norm hr hf (norm_sub_pos_iff.mp hn),div_le_iff₀ hn,mul_comm]
  exact mul_le_mul (h.bound _ (sphere_subset_closedBall hy)) ha (by positivity) (Real.exp_pos _).le

end Cap
end Disk
end ChargeLimit.Selection
