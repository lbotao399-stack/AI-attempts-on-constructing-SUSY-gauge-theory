import GoT.Defs

/-!
# A test on the real line with zero integral has a compact smooth primitive
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem bound_support {η : ℝ → ℂ} (k : HasCompactSupport η) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, η x ≠ 0 → |x| < t := by
  obtain ⟨r,a⟩ := k.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨|r|+1, by positivity,fun x hx => ?_⟩
  have h := a (subset_tsupport η hx)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
  linarith [le_abs_self r]

theorem primitive {η : ℝ → ℂ} (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η)
    (m : (∫ t, η t) = 0) :
    ∃ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ ∀ x, HasDerivAt Φ (η x) x := by
  obtain ⟨a,_,b⟩ := bound_support k
  let Φ := fun x => ∫ t in (-a)..x, η t
  have h (x : ℝ) : HasDerivAt Φ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (s.continuous.intervalIntegrable _ _)
      s.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter s.continuous.continuousAt
  refine ⟨Φ,contDiff_infty_iff_deriv.mpr ⟨fun x => (h x).differentiableAt,?_⟩,?_,h⟩
  · rwa [show deriv Φ = η from funext fun x => (h x).deriv]
  · refine isCompact_Icc.of_isClosed_subset (isClosed_tsupport Φ)
      (closure_minimal (show Function.support Φ ⊆ Set.Icc (-a) a from ?_) isClosed_Icc)
    intro x hx
    constructor
    · by_contra! lo
      apply hx
      unfold Φ
      rw [intervalIntegral.integral_symm,neg_eq_zero]
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le lo.le]
      intro y hy
      by_contra bad
      exact (not_lt.mpr hy.2) (abs_lt.mp (b y bad)).1
    · by_contra! hi
      apply hx
      refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans m
      intro y hy
      exact ⟨(abs_lt.mp (b y hy)).1, ((abs_lt.mp (b y hy)).2.trans hi).le⟩

#print axioms WeakWard.bound_support
#print axioms WeakWard.primitive
end WeakWard
