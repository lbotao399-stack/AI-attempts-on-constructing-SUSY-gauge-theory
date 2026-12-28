import XuGap.SmoothDomain
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Baire.CompleteMetrizable
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R:UnitResolution H)
def actualSmoothUniform : UniformSpace R.smooth:=
  ⨅ m:ℕ,(R.pieces.p m).toSeminormedAddCommGroup.toUniformSpace
theorem actualSmoothUniform_cauchy {l:Filter R.smooth}
    (hl:@Cauchy R.smooth (actualSmoothUniform R) l) (m:ℕ) {ε:ℝ} (hε:0<ε):
    ∃ t∈l,∀ u∈t,∀ v∈t,R.pieces.p m (u-v)<ε:=by
  have hm:∀ m:ℕ,@Cauchy R.smooth (R.pieces.p m).toSeminormedAddCommGroup.toUniformSpace l:=
    cauchy_iInf_uniformSpace.mp hl
  obtain ⟨t,ht,hh⟩:=((@Metric.cauchy_iff R.smooth (R.pieces.p m).toSeminormedAddCommGroup.toPseudoMetricSpace l).mp (hm m)).2 ε hε
  refine ⟨t,ht,fun u hu v hv=>?_⟩
  exact hh u hu v hv
theorem actualSmoothUniform_hilbertCauchy {l:Filter R.smooth}
    (hl:@Cauchy R.smooth (actualSmoothUniform R) l):
    Cauchy (Filter.map (fun v:R.smooth=>(v:H)) l):=by
  have hl':l.NeBot:=hl.1
  apply Metric.cauchy_iff.mpr
  refine ⟨Filter.map_neBot,fun ε hε=>?_⟩
  obtain ⟨t,ht,hh⟩:=actualSmoothUniform_cauchy R hl 2 (show 0<ε/2 by positivity)
  refine ⟨(fun v:R.smooth=>(v:H)) '' t,Filter.mem_map.mpr (mem_of_superset ht (fun v hv=>⟨v,hv,rfl⟩)),?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_eq_norm]
  exact (R.norm_bound (u-v)).trans_lt (by linarith [hh u hu v hv])
variable [CompleteSpace H]
theorem actualSmoothUniform_complete: @CompleteSpace R.smooth (actualSmoothUniform R):=by
  refine @CompleteSpace.mk R.smooth (actualSmoothUniform R) ?_
  intro l hl
  obtain ⟨y,hy⟩:=CompleteSpace.complete (actualSmoothUniform_hilbertCauchy R hl)
  have hl':l.NeBot:=hl.1
  have htail (m:ℕ) (ε:ℝ) (hε:0<ε):
      ∃ t∈l,∀ v∈t,∀ j:ℕ,(1+(j:ℝ))^m*‖R.band j ((v:H)-y)‖≤ε:=by
    obtain ⟨t,ht,hh⟩:=actualSmoothUniform_cauchy R hl m hε
    refine ⟨t,ht,fun v hv j=>?_⟩
    have hly:Tendsto (fun u:R.smooth=>(u:H)) l (𝓝 y):=hy
    have hT:Tendsto (fun u:R.smooth=>(1+(j:ℝ))^m*‖R.band j ((v:H)-u)‖) l
        (𝓝 ((1+(j:ℝ))^m*‖R.band j ((v:H)-y)‖)):=
      Tendsto.const_mul _ (((R.band j).continuous.tendsto _).comp (tendsto_const_nhds.sub hly)).norm
    apply le_of_tendsto hT
    filter_upwards [ht] with u hu
    exact ((R.pieces.dom m j (v-u)).trans (hh v hv u hu).le)
  have hys:y∈R.smooth:=by
    intro m
    obtain ⟨t,ht,hh⟩:=htail m 1 (by norm_num)
    obtain ⟨v,hv⟩:=Filter.nonempty_of_mem ht
    refine ⟨R.pieces.p m v+1,fun j=>?_⟩
    have he:R.band j y=R.band j (v:H)-R.band j ((v:H)-y):=by rw [map_sub,sub_sub_cancel]
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (R.pieces.dom m j v) (hh v hv j)
  let Y:R.smooth:=⟨y,hys⟩
  refine ⟨Y,?_⟩
  change l≤@nhds R.smooth (actualSmoothUniform R).toTopologicalSpace Y
  unfold actualSmoothUniform
  rw [UniformSpace.toTopologicalSpace_iInf,nhds_iInf]
  apply le_iInf
  intro m
  change @Tendsto R.smooth R.smooth id l (@nhds R.smooth (R.pieces.p m).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace Y)
  apply (@Metric.tendsto_nhds R.smooth R.smooth (R.pieces.p m).toSeminormedAddCommGroup.toPseudoMetricSpace l id Y).mpr
  intro ε hε
  obtain ⟨t,ht,hh⟩:=htail m (ε/2) (by positivity)
  filter_upwards [ht] with v hv
  exact (R.pieces.least (fun j=>hh v hv j)).trans_lt (by linarith)
omit [CompleteSpace H] in
theorem actualSmoothUniform_countable:
    Filter.IsCountablyGenerated (@uniformity R.smooth (actualSmoothUniform R)):=by
  unfold actualSmoothUniform
  rw [iInf_uniformity]
  letI (i:ℕ) : Filter.IsCountablyGenerated (@uniformity R.smooth (R.pieces.p i).toSeminormedAddCommGroup.toUniformSpace):=by
    exact @EMetric.instIsCountablyGeneratedUniformity R.smooth (R.pieces.p i).toSeminormedAddCommGroup.toPseudoMetricSpace.toPseudoEMetricSpace
  apply Filter.iInf.isCountablyGenerated
#print axioms XuGap.actualSmoothUniform_countable
#print axioms XuGap.actualSmoothUniform_complete
#print axioms XuGap.actualSmoothUniform_cauchy
#print axioms XuGap.actualSmoothUniform_hilbertCauchy
end XuGap
