import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale-independent bound for a positive harmonic function on a
three-quarter disk. For the later application, the logarithmic loss
only needs to be harmonic on the inner disk, after removing zeros. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}
open InnerProductSpace

lemma kernel_bound (hr : 0 < R) (hz : ‖z-c‖ ≤ 3*R) (hw : w ∈ sphere c (4*R)) :
    poissonKernel c z w ≤ 7 := by
  have hd := norm_sub_norm_le (w-c) (z-c)
  rw [mem_sphere_iff_norm] at hw
  rw [hw] at hd
  have hp : 0 < 4*R-‖z-c‖ := by linarith
  rw [poissonKernel_def,hw]
  apply (div_le_iff₀ (sq_pos_of_pos (hp.trans_le hd))).mpr
  calc
    _ = (4*R + ‖z-c‖) * (4*R - ‖z-c‖) := by ring
    _ ≤ 7 * (4*R - ‖z-c‖) * (4*R - ‖z-c‖) :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ ≤ _ := by
      rw [mul_assoc,← pow_two]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hd 2) (by norm_num)

lemma harmonic_bound {v : ℂ → ℝ} (hr : 0 < R)
    (h : HarmonicOnNhd v (closedBall c (4*R))) (hp : ∀ x ∈ sphere c (4*R), 0 ≤ v x)
    (hz : ‖z-c‖ ≤ 3*R) : v z ≤ 7 * v c := by
  have hv : ContinuousOn v (sphere c (4*R)) := fun _ hx =>
    (h _ (sphere_subset_closedBall hx)).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn (poissonKernel c z) (sphere c (4*R)) := by
    have hn : ∀ w ∈ sphere c (4*R), ‖(w-c)-(z-c)‖^2 ≠ 0 := by
      intro w hw
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      rw [sub_ne_zero,ne_eq,sub_left_inj]
      rintro rfl
      rw [mem_sphere_iff_norm] at hw
      linarith
    unfold poissonKernel
    fun_prop
  have ha : |4*R| = 4*R := abs_of_pos (by positivity)
  have he := h.circleAverage_poissonKernel_smul
    (mem_ball_iff_norm.mpr (show ‖z-c‖ < 4*R by linarith))
  calc
    v z = Real.circleAverage (poissonKernel c z • v) c (4*R) := he.symm
    _ ≤ Real.circleAverage ((7 : ℝ) • v) c (4*R) := by
      apply Real.circleAverage_mono
      · apply ContinuousOn.circleIntegrable'
        rw [ha]
        exact hk.smul hv
      · apply ContinuousOn.circleIntegrable'
        rw [ha]
        exact continuousOn_const.smul hv
      rw [ha]
      intro w hw
      exact mul_le_mul_of_nonneg_right (kernel_bound hr hz hw) (hp w hw)
    _ = 7 * v c := by
      rw [Real.circleAverage_smul,HarmonicOnNhd.circleAverage_eq (by rwa [ha])]
      rfl

end Disk
end ChargeLimit.Selection
