import TargetLocalNoise.Pointwise
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! One common full-measure smoothness set gives the closed-ball jet. Measurability need only be checked on a dense test subset. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem extend_measurable {S : Set E} (hm : ∀ x ∈ S, AEStronglyMeasurable (fun w => F w x) μ)
    {x : E} (hx : x ∈ closure S) (hc : ∀ᵐ w ∂μ, ContinuousAt (F w) x) :
    AEStronglyMeasurable (fun w => F w x) μ := by
  classical
  let G := fun y w => if y ∈ S then F w y else 0
  have inst := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hg (y : E) : AEStronglyMeasurable (G y) μ := by
    by_cases hy : y ∈ S
    · simpa only [G,if_pos hy] using hm y hy
    · simp only [G,if_neg hy]
      exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[S] x) hg ?_
  filter_upwards [hc] with w hw
  refine (hw.continuousWithinAt (s:=S)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (if_pos hy).symm

structure ClosedControl (μ : Measure Ω) (U : Set E) (F : Ω → E → Y) (b : Ω → ℝ)
    : Prop extends Dominated μ U F b where
  cvx : Convex ℝ U
  through : ∀ᵐ w ∂μ, ∀ x ∈ closure U, ContDiffAt ℝ 6 (F w) x
  control : ∀ᵐ w ∂μ, ∀ k : ℕ, k ≤ 6 → ∀ x ∈ closure U, ‖iteratedFDeriv ℝ k (F w) x‖ ≤ b w

theorem ClosedControl.measured (h : ClosedControl μ U F b) {k : ℕ} (hk : k ≤ 6)
    {x : E} (hx : x ∈ closure U) :
    AEStronglyMeasurable (fun w => iteratedFDeriv ℝ k (F w) x) μ := by
  refine extend_measurable (F:=fun w => iteratedFDeriv ℝ k (F w)) (h.measurable k hk) hx ?_
  exact h.through.mono fun _ hw => (hw x hx).continuousAt_iteratedFDeriv
    (by exact_mod_cast hk)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.extend_measurable
#print axioms TargetLocalNoise.ClosedControl
#print axioms TargetLocalNoise.ClosedControl.measured
