import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.Order.Field
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
noncomputable section
/-- Normalized same-source symmetric difference closes from a genuine
second-order scalar expansion. The first derivative cancels exactly,
and the two quadratic remainders vanish at the same physical origin. -/
theorem actualOldNativeSecondQuotFromTaylorError432
    (F err:ℝ→ℝ)(a b:ℝ)
    (h:∀t,F t=F 0+a*t+b*t^2+t^2*err t)
    (herr:Tendsto err (𝓝 (0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>(F t+F (-t)-2*F 0)/(2*t^2)) (𝓝[≠] (0:ℝ)) (𝓝 b):=by
  have hn:Tendsto (fun t:ℝ=>-t) (𝓝 0) (𝓝 0):=by simpa using (continuous_neg.continuousAt:ContinuousAt (fun t:ℝ=>-t) 0).tendsto
  have he:Tendsto (fun t:ℝ=>err (-t)) (𝓝 0) (𝓝 0):=herr.comp hn
  have hs:Tendsto (fun t:ℝ=>b+(err t+err (-t))/2) (𝓝 0) (𝓝 b):=by
    have hh: Tendsto (fun t:ℝ=>b+(err t+err (-t))/2) (𝓝 0) (𝓝 (b+(0+0)/2)):=
      tendsto_const_nhds.add ((herr.add he).div_const 2)
    simpa using hh
  have hEq:(fun t:ℝ=>b+(err t+err (-t))/2)=ᶠ[𝓝[≠] (0:ℝ)]
      fun t=>(F t+F (-t)-2*F 0)/(2*t^2):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':t≠0:=by simpa using ht
    rw [h t,h (-t)]
    field_simp [ht']
    ring
  exact (hs.mono_left nhdsWithin_le_nhds).congr' hEq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSecondQuotFromTaylorError432

namespace Step17Source.Occupied.Marked
open Filter Set
open scoped Topology
noncomputable section
/-- Actual one-variable symmetric quotient of a locally C² scalar.
The quadratic coefficient is the genuine second derivative /2, not an
independently fitted Taylor polynomial. -/
theorem actualOldNativeSecondQuotContDiffAt432 (f:ℝ→ℝ)(hf:ContDiffAt ℝ 2 f 0):
    Tendsto (fun t:ℝ=>(f t+f (-t)-2*f 0)/(2*t^2)) (𝓝[≠] (0:ℝ))
      (𝓝 (iteratedDeriv 2 f 0/2)):=by
  obtain ⟨u,hu,hcu⟩:=hf.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp hu
  let s:=Metric.ball (0:ℝ) ε
  have hs:0∈s:=Metric.mem_ball_self hε
  have hsN:s∈𝓝 (0:ℝ):=Metric.ball_mem_nhds _ hε
  have hc:ContDiffOn ℝ 2 f s:=hcu.mono hsub
  have ht:=Real.taylor_tendsto (convex_ball (0:ℝ) ε) hs hc
  rw [nhdsWithin_eq_nhds.mpr hsN] at ht
  let a:=iteratedDeriv 1 f 0
  let b:=iteratedDeriv 2 f 0/2
  have hpoly(t:ℝ):taylorWithinEval f 2 s 0 t=f 0+a*t+b*t^2:=by
    rw [show (2:ℕ)=1+1 by decide,taylorWithinEval_succ,
      show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hs,
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball hs]
    simp [a,b]
    ring
  let err:=fun t:ℝ=>(f t-(f 0+a*t+b*t^2))/t^2
  have hErr:Tendsto err (𝓝 (0:ℝ)) (𝓝 0):=by
    change Tendsto (fun t:ℝ=>(f t-taylorWithinEval f 2 s 0 t)/(t-0)^2) (𝓝 0) (𝓝 0) at ht
    simpa only [hpoly,sub_zero,err] using ht
  have hExp:∀t,f t=f 0+a*t+b*t^2+t^2*err t:=by
    intro t
    by_cases h:t=0
    · simp [h]
    · unfold err
      field_simp [h]
      ring
  exact actualOldNativeSecondQuotFromTaylorError432 f err a b hExp hErr
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSecondQuotContDiffAt432
