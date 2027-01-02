import YM.CF.Vp929.Analysis.LogSlit

/-! # Removing individual zeros from the disk in §123

The Poisson estimate is valid for any disk. For the radii 3/4 and
1/2 and the real interval of §123 the reciprocal Blaschke factor
costs at most one inverse distance. Its square root is integrable. -/

noncomputable section
namespace Paper.Vacuum
open Complex ComplexConjugate Filter Function Metric Set Topology MeasureTheory InnerProductSpace
open YM.CF.VolumeRate
open scoped ENNReal
set_option maxHeartbeats 650000

/-- On the concentric disk of half the radius the Poisson kernel
is at most three. Keep the numerator when bounding the denominator. -/
theorem poisson_three {c z u : ℂ} {R : ℝ} (p : 0 < R)
    (hz : ‖z-c‖ ≤ R/2) (hu : u ∈ sphere c R) :
    0 < ‖u-c-(z-c)‖ ∧ poissonKernel c z u ≤ 3 := by
  have e := mem_sphere_iff_norm.mp hu
  have lower := norm_sub_norm_le (u-c) (z-c)
  rw [e] at lower
  have a : 0 < R-‖z-c‖ := by linarith
  have b := a.trans_le lower
  refine ⟨b,?_⟩
  rw [poissonKernel_def,e,div_le_iff₀ (by positivity),sq_sub_sq]
  calc
    _ ≤ (3*(R-‖z-c‖)) * (R-‖z-c‖) := by gcongr; linarith
    _ = 3 * (R-‖z-c‖)^2 := by ring
    _ ≤ _ := by gcongr

/-- Harnack on the inner half disk, continuous up to the circle. -/
theorem harmonic_three {c z : ℂ} {R : ℝ} {f : ℂ → ℝ} (p : 0 < R)
    (hd : HarmonicOnNhd f (closedBall c R))
    (hn : ∀ u ∈ sphere c R, 0 ≤ f u) (hz : ‖z-c‖ ≤ R/2) :
    f z ≤ 3*f c := by
  have hp : ContinuousOn (poissonKernel c z) (sphere c R) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    have a := pow_ne_zero 2 (poisson_three p hz hu).1.ne'
    simp only [show poissonKernel c z =
      fun u => (‖u-c‖^2 - ‖z-c‖^2) / ‖u-c-(z-c)‖^2 from funext (poissonKernel_def c z)]
    fun_prop
  have hf : ContinuousOn f (sphere c R) := fun u hu =>
    (hd _ (sphere_subset_closedBall hu)).1.continuousAt.continuousWithinAt
  have b : z ∈ ball c R := mem_ball_iff_norm.mpr (by linarith)
  have eq := abs_of_pos p
  have a : HarmonicOnNhd f (closedBall c |R|) := by rwa [eq]
  rw [← hd.circleAverage_poissonKernel_smul b,← HarmonicOnNhd.circleAverage_eq a,
    ← smul_eq_mul,← Real.circleAverage_smul]
  refine Real.circleAverage_mono ?_ ?_ ?_
  · exact ContinuousOn.circleIntegrable' (by rw [eq]; exact hp.smul hf)
  · exact ContinuousOn.circleIntegrable' (by rw [eq]; exact continuousOn_const.smul hf)
  rw [eq]
  exact fun u hu => mul_le_mul_of_nonneg_right (poisson_three p hz hu).2 (hn u hu)

/-- Remove a zero of a bounded disk function. Use the divided difference
at the zero itself and the unimodular boundary values everywhere on
the outer circle. The center gain is kept exact. -/
theorem disk_division {R M : ℝ} {c w : ℂ} {f : ℂ → ℂ}
    (hw : w ∈ ball c R) (hwc : w ≠ c) (zero : f w = 0)
    (hd : DifferentiableOn ℂ f (closedBall c R))
    (upper : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c R, ‖g z‖ ≤ M) ∧
      ‖g c‖ = ‖f c‖ * (R/‖w-c‖) ∧
      ∀ z : ℂ, z ≠ w → ‖g z‖ = ‖f z‖ * ‖canonicalFactor R (w-c) (z-c)‖ := by
  have r := (norm_nonneg _).trans_lt (mem_ball_iff_norm.mp hw)
  let g : ℂ → ℂ := fun z =>
    (((R:ℂ)^2 - conj (w-c)*(z-c)) * dslope f w z) / R
  have d : DifferentiableOn ℂ g (closedBall c R) :=
    ((Differentiable.differentiableOn (show Differentiable ℂ
      (fun z : ℂ => (R:ℂ)^2 - conj (w-c)*(z-c)) by fun_prop)).mul
      ((differentiableOn_dslope (closedBall_mem_nhds_of_mem hw)).mpr hd)).div_const _
  have eq (z : ℂ) (a : z ≠ w) :
      ‖g z‖ = ‖f z‖ * ‖canonicalFactor R (w-c) (z-c)‖ := by
    rw [← norm_mul]
    congr 1
    simp only [g,dslope_of_ne _ a,slope_def_field,zero,sub_zero,canonicalFactor_apply,
      sub_sub_sub_cancel_right,div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨g,d,?_,?_,eq⟩
  · have bd (u : ℂ) (h : u ∈ frontier (ball c R)) : ‖g u‖ ≤ M := by
      rw [frontier_ball c r.ne'] at h
      have ne : u ≠ w := fun e => (mem_ball_iff_norm.mp hw).ne (e ▸ mem_sphere_iff_norm.mp h)
      have a := mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hw)
      have b := mem_sphere_zero_iff_norm.mpr (mem_sphere_iff_norm.mp h)
      rw [eq u ne,norm_canonicalFactor_eval_circle_eq_one a b,mul_one]
      exact upper u (sphere_subset_closedBall h)
    intro z hz
    apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (d.diffContOnCl_ball (Subset.refl _)) bd
    rwa [closure_ball c r.ne']
  rw [eq c hwc.symm,sub_self,canonicalFactor_apply,mul_zero,sub_zero,
    norm_div,norm_pow,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos r,zero_sub,norm_neg]
  field_simp

/-- For the radii in §123, the numerator after division by the
outer radius is at most 11/12. A unit coefficient suffices. -/
theorem factor_real {c x : ℝ} {w : ℂ} (h : ‖w-c‖ ≤ 1/2)
    (q : ‖(x:ℂ)-c‖ ≤ 1/4) (ne : x ≠ w.re) :
    ‖canonicalFactor (3/4) (w-c) (x-c)‖ ≤ |x-w.re|⁻¹ := by
  have a : |x-w.re| ≤ ‖(x:ℂ)-w‖ := abs_re_le_norm ((x:ℂ)-w)
  have b := abs_pos.mpr (sub_ne_zero.mpr ne)
  have p := b.trans_le a
  rw [canonicalFactor_apply,norm_div,sub_sub_sub_cancel_right,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num),← one_div]
  rw [div_le_div_iff₀ (by positivity) b,one_mul]
  refine mul_le_mul ?_ a b.le (by norm_num)
  · refine (norm_sub_le ..).trans ?_
    rw [norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num),norm_mul,norm_conj]
    nlinarith [norm_nonneg (w-(c:ℂ)),norm_nonneg ((x:ℂ)-c)]

/-- Integral at one projected zero, with no dependence on its location. -/
theorem kernel_integral (y : ℝ) :
    (∫ x in Ioc (-1+y) (1+y), |x-y|^(-(1/2):ℝ)) = 4 := by
  let f (x : ℝ) := |x|^(-(1/2):ℝ)
  have first : (∫ x in (0:ℝ)..1, f x) = 2 := by
    have a : EqOn f (fun x => x^(-(1/2):ℝ)) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      intro x hx
      simp only [f,abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr a,integral_rpow (.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have second : (∫ x in (-1:ℝ)..0, f x) = 2 := by
    have z := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
    have e : (fun x => f (-x)) = f := by ext x; simp [f]
    simpa only [e,neg_zero,first,eq_comm] using z
  have good {a b : ℝ} (h : (∫ x in a..b, f x) = 2) :
      IntervalIntegrable f volume a b := by
    by_contra bad
    rw [intervalIntegral.integral_undef bad] at h
    norm_num at h
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right f y,add_sub_cancel_right,add_sub_cancel_right,
    ← intervalIntegral.integral_add_adjacent_intervals (good second) (good first),first,second]
  norm_num

theorem projected_integral {c : ℝ} {w : ℂ} (hc : |c| ≤ 1/8)
    (hw : ‖w-c‖ ≤ 1/2) :
    Integrable (fun x : ℝ => |x-w.re|^(-(1/2):ℝ)) choiceMeasure ∧
    (∫ x, |x-w.re|^(-(1/2):ℝ) ∂choiceMeasure) ≤ 4 := by
  have e := kernel_integral w.re
  have a : IntegrableOn (fun x : ℝ => |x-w.re|^(-(1/2):ℝ))
      (Ioc (-1+w.re) (1+w.re)) volume := by
    by_contra bad
    rw [integral_undef bad] at e
    norm_num at e
  have b : Ioc (0:ℝ) (1/8) ⊆ Ioc (-1+w.re) (1+w.re) := by
    have t : |w.re-c| ≤ 1/2 := (abs_re_le_norm (w-c)).trans hw
    obtain ⟨l,u⟩ := abs_le.mp t
    obtain ⟨v,z⟩ := abs_le.mp hc
    rintro x ⟨p,q⟩
    constructor <;> linarith
  refine ⟨a.mono_set b,le_trans ?_ e.le⟩
  exact setIntegral_mono_set a
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall b)

end Paper.Vacuum
end
