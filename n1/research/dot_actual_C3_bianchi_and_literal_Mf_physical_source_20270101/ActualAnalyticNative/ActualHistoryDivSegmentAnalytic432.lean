import ActualHistoryDivSegmentSeries432
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint complex analyticity of the actual finite segment integral
at a zero struck coordinate. The actual P_t fixes the same center
and contracts physical sup norm; integrate the analytic formal
multilinear coefficients termwise with a true summable dominator.
Source candidate only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set Filter
open scoped Topology BigOperators Interval ENNReal NNReal

/-- Actual integrated formal series converges on every strictly
smaller genuine ball. All coordinates remain complex and are
expanded jointly around p0, not separately one-variable. -/
theorem actualHistorySegmentSeriesOnBall432 (g:HistMomentum→ℂ)
    (A:FormalMultilinearSeries ℂ HistMomentum ℂ)(p0:HistMomentum)(a:Fin 4)
    (hp0:p0 a=0)(r:ℝ≥0∞)(hA:HasFPowerSeriesOnBall g A p0 r)
    (r0:ℝ≥0)(hr0:0<r0)(hr:r0<r):
    HasFPowerSeriesOnBall (fun p:HistMomentum=>∫t in (0:ℝ)..1,g (histMomentumLine p a t))
      (actualHistSegmentSeries432 A a) p0 r0:=by
  let Q:=actualHistSegmentSeries432 A a
  let b:ℕ→ℝ:=fun n=>‖A n‖*(r0:ℝ)^n
  have hb:Summable b:=A.summable_norm_mul_pow (hr.trans_le hA.r_le)
  have hQ:Summable fun n=>‖Q n‖*(r0:ℝ)^n:=by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ hb
    intro n
    exact mul_le_mul_of_nonneg_right (actualHistSegmentSeriesNorm432 A a n) (by positivity)
  refine ⟨Q.le_radius_of_summable hQ,by exact_mod_cast hr0,?_⟩
  intro x hx
  have hxnn:‖x‖₊<r0:=by exact_mod_cast (mem_eball_zero_iff.mp hx)
  have hxnorm:‖x‖<(r0:ℝ):=hxnn
  let μ:=volume.restrict (Set.Ioc (0:ℝ) 1)
  let F:ℕ→ℝ→ℂ:=fun n t=>A n (fun _:Fin n=>actualHistSegmentCLM432 a t x)
  let target:ℝ→ℂ:=fun t=>g (histMomentumLine (p0+x) a t)
  have hmeas (n:ℕ):AEStronglyMeasurable (F n) μ:=by
    have hc:Continuous (F n):=(A n).cont.comp (continuous_pi fun _=>
      (actualHistSegmentCLMContinuous432 a).clm_apply continuous_const)
    exact hc.aestronglyMeasurable
  have hmem:∀ᵐ t∂μ,t∈Set.Ioc (0:ℝ) 1:=ae_restrict_mem measurableSet_Ioc
  have hnorm (t:ℝ)(ht:t∈Set.Ioc (0:ℝ) 1):‖actualHistSegmentCLM432 a t x‖≤‖x‖:=
    ((actualHistSegmentCLM432 a t).le_opNorm x).trans (by
      calc
        _≤1*‖x‖:=mul_le_mul_of_nonneg_right
          (actualHistSegmentCLMContractive432 a t ⟨ht.1.le,ht.2⟩) (norm_nonneg x)
        _=‖x‖:=one_mul _)
  have hbound (n:ℕ):∀ᵐ t∂μ,‖F n t‖≤b n:=by
    filter_upwards [hmem] with t ht
    calc
      _≤‖A n‖*∏i:Fin n,‖actualHistSegmentCLM432 a t x‖:=(A n).le_opNorm _
      _≤‖A n‖*∏i:Fin n,(r0:ℝ):=by
        gcongr with i
        exact (hnorm t ht).trans hxnorm.le
      _=b n:=by simp [b]
  have hlimit:∀ᵐ t∂μ,HasSum (fun n=>F n t) (target t):=by
    filter_upwards [hmem] with t ht
    have hx' : actualHistSegmentCLM432 a t x ∈ Metric.eball (0:HistMomentum) r:=by
      apply mem_eball_zero_iff.mpr
      have hm:‖actualHistSegmentCLM432 a t x‖₊≤‖x‖₊:=hnorm t ht
      exact (show (‖actualHistSegmentCLM432 a t x‖₊:ℝ≥0∞)≤(‖x‖₊:ℝ≥0∞) from by exact_mod_cast hm).trans_lt
        ((show (‖x‖₊:ℝ≥0∞)<(r0:ℝ≥0∞) from by exact_mod_cast hxnn).trans hr)
    have he:histMomentumLine (p0+x) a t=p0+actualHistSegmentCLM432 a t x:=by
      rw [←actualHistSegmentCLMRead432, map_add,actualHistSegmentCLMFixZero432 a t p0 hp0]
    simpa [F,target,he] using hA.hasSum hx'
  have hint0 : IntervalIntegrable (fun _:ℝ=>∑' n,b n) volume 0 1 := intervalIntegrable_const
  have hint:Integrable (fun _:ℝ=>∑' n,b n) μ := hint0.1
  have hs:=hasSum_integral_of_dominated_convergence (fun n (_:ℝ)=>b n) hmeas hbound
    (Eventually.of_forall (fun _=>hb)) hint hlimit
  have hApply (n:ℕ):Q n (fun _:Fin n=>x)=∫t,F n t ∂μ:=by
    rw [actualHistSegmentSeriesApply432 A a n x,intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)] <;> rfl
  have hTarget:(∫t in (0:ℝ)..1,g (histMomentumLine (p0+x) a t))=∫t,target t ∂μ:=by
    rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)] <;> rfl
  change HasSum (fun n=>Q n (fun _:Fin n=>x)) _
  rw [hTarget]
  simp_rw [hApply]
  exact hs

/-- Analytic actual segment integral at a zero struck coordinate,
from genuine joint analytic input at that SAME center. -/
theorem actualHistorySegmentIntegralAnalyticAtZero432 (g:HistMomentum→ℂ)
    (p:HistMomentum)(a:Fin 4)(hp:p a=0)(h:AnalyticAt ℂ g p):
    AnalyticAt ℂ (fun q:HistMomentum=>∫t in (0:ℝ)..1,g (histMomentumLine q a t)) p:=by
  obtain ⟨A,r,hA⟩:=h
  obtain ⟨r0,hr0,hr⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hA.r_pos
  exact ⟨actualHistSegmentSeries432 A a,r0,
    actualHistorySegmentSeriesOnBall432 g A p a hp r hA r0 (by exact_mod_cast hr0) hr⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistorySegmentIntegralAnalyticAtZero432
