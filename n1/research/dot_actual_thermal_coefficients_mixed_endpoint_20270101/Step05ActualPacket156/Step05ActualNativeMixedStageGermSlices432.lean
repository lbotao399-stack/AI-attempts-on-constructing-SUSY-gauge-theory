import Step05ActualNativeMixedStageFirstDerivativeJet432
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Pull a genuine two-variable physical germ to the fine line at
every external point of a smaller actual neighborhood. No uniform
period neighborhood inferred; actual weak masks must persist there.
The inner marked variable is independent and applied after the
external left insertion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Topology ContDiff
open Filter
variable {E B F:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup F][NormedSpace ℝ F]

theorem rawTopNativeMixedStageGermSlices432(f g:E×B→F)(b:B)(hEq:f=ᶠ[𝓝 0] g):
    ∀ᶠ a in 𝓝 (0:E), f (a,0)=g (a,0)∧∀ᶠ t:ℝ in 𝓝 0,f (a,t•b)=g (a,t•b):=by
  change {p:E×B|f p=g p}∈𝓝 (0:E×B) at hEq
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hEq
  have ha:∀ᶠ a in 𝓝 (0:E),‖a‖<r:=by
    filter_upwards [Metric.ball_mem_nhds (0:E) hr] with a ha
    simpa [Metric.mem_ball,dist_zero_right] using ha
  have ht:∀ᶠ t:ℝ in 𝓝 0,‖t•b‖<r:=by
    have h:ContinuousAt (fun t:ℝ=>t•b) 0:=continuous_id.continuousAt.smul continuousAt_const
    have hh:∀ᶠ t:ℝ in 𝓝 0,t•b∈Metric.ball (0:B) r:=h.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0:B) hr)
    simpa [Metric.mem_ball,dist_zero_right] using hh
  filter_upwards [ha] with a ha'
  have hmem(t:ℝ)(ht':‖t•b‖<r):(a,t•b)∈Metric.ball (0:E×B) r:=by
    rw [Metric.mem_ball,dist_zero_right]
    change max ‖a‖ ‖t•b‖<r
    exact max_lt ha' ht'
  refine ⟨?_,?_⟩
  · have h:=hball (hmem 0 (by simpa using hr))
    simpa using h
  · filter_upwards [ht] with t ht'
    exact hball (hmem t ht')

theorem rawTopNativeMixedStageExternalDifferentiable432(g:E×B→F)(h:ContDiffAt ℝ 1 g 0):
    ∀ᶠ a in 𝓝 (0:E),DifferentiableAt ℝ g (a,0):=by
  have hU:ContDiffWithinAt ℝ 1 g Set.univ 0:=h.contDiffWithinAt
  obtain ⟨u,hu,h0,hC⟩:=hU.contDiffOn' (m:=1) le_rfl (by simp)
  have hg:ContDiffOn ℝ 1 g u:=by simpa using hC
  have hC0:ContinuousAt (fun a:E=>(a,(0:B))) 0:=continuous_id.continuousAt.prodMk continuousAt_const
  have h0pair:((0:E),(0:B))∈u:=h0
  have he:∀ᶠ a in 𝓝 (0:E),(a,(0:B))∈u:=hC0.preimage_mem_nhds (hu.mem_nhds h0pair)
  filter_upwards [he] with a ha
  exact (hg.contDiffAt (hu.mem_nhds ha)).differentiableAt (by norm_num)

theorem rawTopNativeMixedStageFineLineDeriv432(g:E×B→F)(a:E)(b:B)(h: DifferentiableAt ℝ g (a,0)):
    deriv (fun t:ℝ=>g (a,t•b)) 0=fderiv ℝ g (a,0) (0,b):=by
  have hl:HasDerivAt (fun t:ℝ=>(a,t•b)) (0,b) 0:=by
    simpa using (hasDerivAt_const (0:ℝ) a).prodMk ((hasDerivAt_id (0:ℝ)).smul_const b)
  have hh:HasFDerivAt g (fderiv ℝ g (a,0)) (a,(0:ℝ)•b):=by simpa using h.hasFDerivAt
  exact (hh.comp_hasDerivAt 0 hl).deriv

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMixedStageGermSlices432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMixedStageExternalDifferentiable432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMixedStageFineLineDeriv432
