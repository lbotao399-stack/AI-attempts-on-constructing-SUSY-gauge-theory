import XuGap.OriginalU10PointWordWeight851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
variable {J H:Type} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
 (p:J→Momentum) (r:ℝ)(hr:0<r) (V:(J→Momentum)→H)
 (hV:ContinuousOn V (Set.pi Set.univ (fun j=>Metric.closedBall (p j) r)))
 (e:ℝ) (hVclose:∀ x∈Set.pi Set.univ (fun j=>Metric.closedBall (p j) r),‖V x-V p‖≤e)
include hV hVclose in
/-- Actual original point-vector density is needed only on the compact
strictly chronological configuration box. Its normalized product word
integral is defined and approximates the original point vector, with
no arbitrary global extension continuity hypothesis. -/
theorem originalU10PointWeightApprox851:
    ‖(∫ x,originalU10PointWordWeight851 p r hr x • V x ∂volume)-V p‖≤e:=by
  let K:=Set.pi Set.univ (fun j=>Metric.closedBall (p j) r)
  let w:=originalU10PointWordWeight851 p r hr
  have hK:IsCompact K:=by
    have he:K={x:J→Momentum | ∀ j,x j∈Metric.closedBall (p j) r}:=by
      ext x;simp [K,Set.pi]
    rw [he]
    exact isCompact_pi_infinite (fun j=>isCompact_closedBall _ _)
  have hc:Continuous w:=by
    unfold w originalU10PointWordWeight851
    exact continuous_finset_prod _ (fun j _=>(ContDiffBump.continuous_normed _).comp (continuous_apply j))
  have hwK:∀ x,w x≠0→x∈K:=by
    intro x hx j hj
    exact (originalU10PointWeight_support851 p r hr x hx j).le
  have hint:IntegrableOn (fun x=>w x • V x) K volume:=
    (hc.continuousOn.smul hV).integrableOn_compact hK
  have hh:K.indicator (fun x=>w x • V x)=(fun x=>w x • V x):=by
    funext x
    by_cases hx:x∈K
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_not_mem hx]
      have hzero:w x=0:=not_not.mp (mt (hwK x) hx)
      simp [hzero]
  have hvw:Integrable (fun x=>w x • V x) volume:=by
    rw [←hh,integrable_indicator_iff hK.measurableSet]
    exact hint
  exact originalU10NormalizedWordApprox851 volume V w (V p) e
    (originalU10PointWeight_integrable851 p r hr) hvw
    (originalU10PointWeight_integral851 p r hr)
    (Filter.Eventually.of_forall (originalU10PointWeight_nonneg851 p r hr))
    (Filter.Eventually.of_forall (fun x hx=>hVclose x (hwK x hx)))
#print axioms originalU10PointWeightApprox851
end
end XuGap.NativeSchwartz
