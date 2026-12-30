import HcvRange
import FoEDense

/-!
# Continuation from real time on the range and the one-sided contraction law
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}

theorem contract (b : Heat P) (t : ℝ≥0) (v : H) : ‖P t v‖ ≤ ‖v‖ :=
  ((P t).le_opNorm v).trans ((mul_le_of_le_one_left (norm_nonneg v) (b.norm t)))

theorem analytic_time : AnalyticClaim := by
  intro H _ _ _ P U b g w v
  obtain ⟨y,c,l⟩ := mem_closure_iff_seq_limit.mp (g.dense v)
  choose u e using c
  have h : Tendsto (fun n => P 1 (u n)) atTop (𝓝 v) :=
    l.congr (fun n => (e n).symm)
  let f : H → ℂ → ℂ := fun y z => ⟪w,P z.im.toNNReal (U z.re y)⟫_ℂ
  have k : TendstoUniformlyOn (fun n => f (P 1 (u n))) (f v) atTop {z | 0 < z.im} := by
    have r : Tendsto (fun n => ‖w‖ * ‖v - P 1 (u n)‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((tendsto_const_nhds (x := v)).sub h).norm.const_mul ‖w‖
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    filter_upwards [r.eventually (gt_mem_nhds e)] with n hn z _
    apply lt_of_le_of_lt _ hn
    rw [dist_eq_norm]
    unfold f
    rw [← inner_sub_right,← map_sub,← map_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((contract b _ _).trans (le_of_eq ((U _).norm_map _))) (norm_nonneg _))
  exact k.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => regularized b g w (u n))
    (isOpen_lt continuous_const continuous_im)

theorem continuation : CurveClaim := by
  intro T P b g
  refine ⟨fun t _ v => contract b _ _,fun v => ?_,
    univ,dense_univ,fun w _ v _ => analytic_time b g w v⟩
  have l := ((b.strong v).comp continuous_real_toNNReal).tendsto (0 : ℝ)
  simpa [Function.comp_def,b.zero] using l.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

#print axioms HeatCurve.contract
#print axioms HeatCurve.analytic_time
#print axioms HeatCurve.continuation
end HeatCurve
