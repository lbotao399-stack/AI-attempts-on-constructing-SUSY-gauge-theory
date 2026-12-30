import HcvCurve
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniform error independent of the positive time and the real displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem analytic (r : C(X,ℂ)) :
    DifferentiableOn ℂ (curve r) {z | 0 < z.im} := by
  let u : ℕ → ℝ := fun n => (n + 1 : ℝ)⁻¹
  have d (n : ℕ) : 0 < u n := by unfold u; positivity
  have h : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
    (fun n => one_div _)
  have e : Tendsto (fun n => u n + u n) atTop (𝓝 0) := by simpa using h.add h
  have k : TendstoUniformlyOn (fun n => approx r (d n)) (curve r) atTop
      {z | 0 < z.im} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε p
    filter_upwards [e.eventually (gt_mem_nhds p),h.eventually (gt_mem_nhds zero_lt_one)]
      with n hn j w hw
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hn
    rw [ContinuousMap.norm_le _ (add_nonneg (d n).le (d n).le)]
    intro x
    rw [ContinuousMap.sub_apply,approx_apply]
    exact error hw (r x) (d n) (le_of_lt j)
  exact k.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (smooth r (d n)).differentiableOn)
    (isOpen_lt continuous_const continuous_im)

#print axioms HeatCurve.analytic
end HeatCurve
