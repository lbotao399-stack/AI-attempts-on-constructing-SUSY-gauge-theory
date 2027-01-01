import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Interval
set_option maxHeartbeats 1000000

/-- Uniform derivative domination on a compact local ball times the
fixed real parameter interval. The ball is chosen inside the actual
open analytic neighborhood of each evaluation point. -/
theorem actualCompactParametricIntegralDifferentiable432
    {H:Type*}[NormedAddCommGroup H][NormedSpace ℂ H][ProperSpace H]
    (F:H→ℝ→ℂ)(U:Set H)(hU:IsOpen U)
    (hc:ContinuousOn (fun pt:H×ℝ=>F pt.1 pt.2) (U×ˢ Icc (0:ℝ) 1))
    (hpD:ContinuousOn (fun pt:H×ℝ=>fderiv ℂ (fun x=>F x pt.2) pt.1) (U×ˢ Icc (0:ℝ) 1))
    (hF:∀x∈U,∀t∈Icc (0:ℝ) 1,DifferentiableAt ℂ (fun q=>F q t) x):
    DifferentiableOn ℂ (fun x=>∫ t in (0:ℝ)..1,F x t) U:=by
  intro p hp
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let K:=Metric.closedBall p (r/2)
  have hK:K⊆U := fun x hx=>hball ((Metric.closedBall_subset_ball (by linarith : r/2<r)) hx)
  have hKn:K∈𝓝 p := Metric.closedBall_mem_nhds p (by positivity)
  have hpK:p∈K:=Metric.mem_closedBall_self (by positivity)
  have hcomp:IsCompact (K×ˢ Icc (0:ℝ) 1):=(isCompact_closedBall p _).prod isCompact_Icc
  let G:=fun pt:H×ℝ=>fderiv ℂ (fun x=>F x pt.2) pt.1
  have hG:ContinuousOn G (K×ˢ Icc (0:ℝ) 1):=hpD.mono (prod_mono hK Subset.rfl)
  obtain ⟨B,hB⟩:BddAbove ((fun pt=>‖G pt‖) '' (K×ˢ Icc (0:ℝ) 1)):=
    (hcomp.image_of_continuousOn hG.norm).bddAbove
  have hFcont:∀x∈K,ContinuousOn (F x) (Icc (0:ℝ) 1):=by
    intro x hx
    have ht:ContinuousOn (fun t:ℝ => (x,t)) (Icc (0:ℝ) 1):=(continuous_const.prodMk continuous_id).continuousOn
    exact hc.comp ht (fun t ht=>⟨hK hx,ht⟩)
  have hGcont:ContinuousOn (fun t:ℝ=>G (p,t)) (Icc (0:ℝ) 1):=by
    have ht:ContinuousOn (fun t:ℝ => (p,t)) (Icc (0:ℝ) 1):=(continuous_const.prodMk continuous_id).continuousOn
    exact hG.comp ht (fun t ht=>⟨hpK,ht⟩)
  have hIt:Set.uIoc (0:ℝ) 1 ⊆ Icc 0 1:=by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Ioc_subset_Icc_self
  have hM:∀ᶠ x in 𝓝 p,AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)):=by
    filter_upwards [hKn] with x hx
    exact ((hFcont x hx).mono hIt).aestronglyMeasurable measurableSet_uIoc
  have hInt:IntervalIntegrable (F p) volume 0 1:=
    (hFcont p hpK).intervalIntegrable_of_Icc (by norm_num)
  have hGmeas:AEStronglyMeasurable (fun t:ℝ=>G (p,t)) (volume.restrict (Set.uIoc 0 1)):=
    (hGcont.mono hIt).aestronglyMeasurable measurableSet_uIoc
  have hBound:∀ᵐ t:ℝ ∂volume,t∈Set.uIoc 0 1→∀x∈K,‖G (x,t)‖≤B:=
    Filter.Eventually.of_forall (fun t ht x hx=>hB ⟨(x,t),⟨hx,hIt ht⟩,rfl⟩)
  have hDiff:∀ᵐ t:ℝ ∂volume,t∈Set.uIoc 0 1→∀x∈K,HasFDerivAt (fun q=>F q t) (G (x,t)) x:=
    Filter.Eventually.of_forall (fun t ht x hx=>(hF x (hK hx) t (hIt ht)).hasFDerivAt)
  have hD:=intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le hKn hM hInt hGmeas hBound (intervalIntegrable_const (c:=B)) hDiff
  exact hD.differentiableAt.differentiableWithinAt

#print axioms actualCompactParametricIntegralDifferentiable432
