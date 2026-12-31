import ChargeLimit.DiskMix

/-! Geometry and measurability on a real test interval. The
comparison point of the holomorphic family may be complex. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}

structure Window (a b : ℝ) (c : ℂ) (R : ℝ) : Prop where
  order : a ≤ b
  size : ∀ x ∈ Icc a b, ‖(x:ℂ)-c‖ ≤ 3*R

namespace Window
variable (I : Window a b c R)
include I

lemma project (hx : x ∈ Icc a b) : |x-c.re| ≤ 3*R := by
  simpa using (Complex.abs_re_le_norm ((x:ℂ)-c)).trans (I.size x hx)

lemma length : volume.real (Ioc a b) ≤ 6*R := by
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr I.order)]
  linarith only [(abs_le.mp (I.project (left_mem_Icc.mpr I.order))).1,
    (abs_le.mp (I.project (right_mem_Icc.mpr I.order))).2]

lemma projected (hr : 0 < R) (hw : w ∈ closedBall c (4*R)) :
    Ioc a b ⊆ Ioc (w.re-9*R) (w.re+9*R) := by
  have he : |w.re-c.re| ≤ 4*R := by
    simpa using (Complex.abs_re_le_norm (w-c)).trans (mem_closedBall_iff_norm.mp hw)
  intro x hx
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp (I.project (Ioc_subset_Icc_self hx))
  constructor <;> linarith

lemma kernel_bound (hr : 0 < R) (hw : w ∈ closedBall c (4*R)) :
    IntegrableOn (kernel (9*R) w.re) (Ioc a b) ∧
    (∫ x in Ioc a b, kernel (9*R) w.re x) ≤ 36*R := by
  obtain ⟨hi,he⟩ := kernel_integral (show 0 < 9*R by positivity) w.re
  refine ⟨hi.mono_set (I.projected hr hw),?_⟩
  refine (setIntegral_mono_set hi (Eventually.of_forall (kernel_nonneg _ _))
    (Eventually.of_forall (fun _ hx => I.projected hr hw hx))).trans_eq ?_
  rw [he]
  ring

lemma in_disk (hr : 0 < R) (hx : x ∈ Ioc a b) : (x:ℂ) ∈ closedBall c (4*R) :=
  mem_closedBall_iff_norm.mpr ((I.size x (Ioc_subset_Icc_self hx)).trans (by linarith))

lemma measurable_loss (h : Cap c R M f) :
    AEMeasurable (fun x : ℝ => loss M f x) (volume.restrict (Ioc a b)) := by
  have hc : ContinuousOn (fun x : ℝ => f x) (Ioc a b) :=
    h.analytic.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => ball_subset_closedBall (h.inner (I.in_disk h.radius hx)))
  exact aemeasurable_const.sub ((hc.aemeasurable measurableSet_Ioc).norm.log)

lemma measurable_moment (h : Cap c R M f) (n : ℕ) :
    AEStronglyMeasurable (moment M f n) (volume.restrict (Ioc a b)) :=
  ((I.measurable_loss h).div_const _).exp.aestronglyMeasurable

end Window
end Disk
end ChargeLimit.Selection
