import XuGap.CompactScale
import XuGap.HookDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The time average has integral one

The transition starts at zero and ends at one. In particular it is
constant off the interval [-1,1] in Xu E.1.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

def hookStep (R t : ℝ) : ℝ := Real.smoothTransition (R⁻¹ * t)

theorem hookStep_smooth (R : ℝ) : ContDiff ℝ ∞ (hookStep R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

variable {R : ℝ}

theorem hookStep_early (hr : 0 < R) {t : ℝ} (h : t ≤ 0) : hookStep R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

theorem hookStep_late (hr : 0 < R) {t : ℝ} (h : R ≤ t) : hookStep R t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ hr).mpr (by simpa using h))

theorem hookStep_const (hr : 0 < R) {t : ℝ} (ht : R < |t|) :
    hookStep R =ᶠ[𝓝 t] (fun _ => hookStep R t) := by
  rcases lt_abs.mp ht with ht|ht
  · filter_upwards [lt_mem_nhds ht] with y hy
    exact (hookStep_late hr hy.le).trans (hookStep_late hr ht.le).symm
  · have hn : t < 0 := by linarith
    filter_upwards [gt_mem_nhds hn] with y hy
    exact (hookStep_early hr hy.le).trans (hookStep_early hr hn.le).symm

theorem hookStep_compact (hr : 0 < R) : HasCompactSupport (deriv (hookStep R)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) R)
  intro t ht
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  by_contra! hn
  apply ht
  rw [(hookStep_const hr hn).deriv_eq,deriv_const']

theorem hookStep_mass (hr : 0 < R) : (∫ t, deriv (hookStep R) t) = 1 := by
  have he : Tendsto (hookStep R) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (hookStep_early hr ht).symm)
  have hl : Tendsto (hookStep R) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R] with t ht
      exact (hookStep_late hr ht).symm)
  have hi := ((hookStep_smooth R).continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (μ := volume) (hookStep_compact hr)
  simpa using integral_of_hasDerivAt_of_tendsto
    (fun t => ((hookStep_smooth R).differentiable (by simp) t).hasDerivAt) hi he hl

def hookTheta (R : ℝ) : HookFn :=
  ⟨fun x => hookStep R (timePart x), (hookStep_smooth R).comp timePart.contDiff⟩

theorem hookD_theta (R : ℝ) (i : HookIdx) (x : Momentum) :
    (hookD i (hookTheta R)).val x =
    if i = 0 then deriv (hookStep R) (timePart x) else 0 := by
  change fderiv ℝ (hookStep R ∘ timePart) x (hookUnit i) = _
  rw [fderiv_comp x ((hookStep_smooth R).differentiable (by simp) _)
    (timePart.differentiable x),timePart.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (hookStep R) (timePart x) (hookUnit i 0) = _
  by_cases h : i = 0
  · subst i
    rw [if_pos rfl,show hookUnit 0 0 = 1 by simp [hookUnit,EuclideanSpace.single_apply]]
    rfl
  simp [hookUnit,EuclideanSpace.single_apply,h,Ne.symm h]

#print axioms XuGap.hookStep_smooth
#print axioms XuGap.hookStep_early
#print axioms XuGap.hookStep_late
#print axioms XuGap.hookStep_const
#print axioms XuGap.hookStep_compact
#print axioms XuGap.hookStep_mass
#print axioms XuGap.hookD_theta

end XuGap
