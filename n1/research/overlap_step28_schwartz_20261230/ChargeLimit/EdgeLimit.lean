import ChargeLimit.FlowConverse

/-! A contractive tube action which recovers each vector on the
time axis has real boundary operators. Convergence on each fixed
vector is uniform over all real translations. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

def Nondegenerate (K : Flow E) : Prop := K.recovered = ⊤

omit [CompleteSpace E] in
lemma Flow.step_distance (K : Flow E) (hs : 0 < s) (ht : 0 < t) (x : X) (v : E) :
    dist (K.move s x v) (K.move (s+t) x v) ≤ dist v (K.act (tick t) v) := by
  have h := K.move_mul hs ht x 0
  rw [add_zero,Flow.move_zero] at h
  rw [← h]
  change dist (K.move s x v) (K.move s x (K.act (tick t) v)) ≤ _
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact contract_vec (K.move_norm hs x) _

omit [CompleteSpace E] in
lemma Flow.two_fronts (K : Flow E) (hs : 0 < s) (ht : 0 < t) (x : X) (v : E) :
    dist (K.move s x v) (K.move t x v) ≤
      dist v (K.act (tick t) v) + dist v (K.act (tick s) v) := by
  refine (dist_triangle_right _ _ (K.move (s+t) x v)).trans ?_
  exact add_le_add (K.step_distance hs ht x v) (by rw [add_comm s t]; exact K.step_distance ht hs x v)

namespace Nondegenerate
variable (h : Nondegenerate K)
include h

omit [CompleteSpace E] in
theorem tick (v : E) :
    Tendsto (fun t => K.act (Heat.tick t) v) (𝓝[>] 0) (𝓝 v) :=
  K.recover (show v ∈ K.recovered by rw [h]; trivial)

theorem exists_limit (x : X) (v : E) :
    ∃ w, Tendsto (fun t => K.move t x v) (𝓝[>] 0) (𝓝 w) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  let S := {s : ℝ | 0 < s ∧ dist v (K.act (Heat.tick s) v) < ε/2}
  have hh := tendsto_const_nhds (x:=v) |>.dist (h.tick v)
  rw [dist_self] at hh
  have ht : S ∈ 𝓝[>] 0 := eventually_mem_nhdsWithin.and (hh.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨(fun s => K.move s x v) '' S,image_mem_map ht,?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact (K.two_fronts hr.1 hs.1 x v).trans_lt ((add_lt_add hs.2 hr.2).trans_eq (add_halves ε))

def edge (h : Nondegenerate K) (x : X) (v : E) := (h.exists_limit x v).choose

theorem limit (x : X) (v : E) :
    Tendsto (fun t => K.move t x v) (𝓝[>] 0) (𝓝 (h.edge x v)) :=
  (h.exists_limit x v).choose_spec

theorem estimate (ht : 0 < t) (x : X) (v : E) :
    dist (K.move t x v) (h.edge x v) ≤ dist v (K.act (Heat.tick t) v) := by
  have he := ((tendsto_const_nhds (x:=v)).dist (h.tick v)).add_const
    (dist v (K.act (Heat.tick t) v))
  rw [dist_self,zero_add] at he
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (h.limit x v)) he
    (eventually_mem_nhdsWithin.mono fun _ hs => K.two_fronts ht hs x v)

theorem continuous (v : E) : Continuous fun x => h.edge x v := by
  have hu : TendstoUniformly (fun s x => K.move s x v) (fun x => h.edge x v) (𝓝[>] 0) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    have ht := (tendsto_const_nhds (x:=v)).dist (h.tick v)
    rw [dist_self] at ht
    filter_upwards [eventually_mem_nhdsWithin,ht.eventually (gt_mem_nhds he)] with s hs hh x
    rw [dist_comm]
    exact (h.estimate hs x v).trans_lt hh
  apply hu.continuous
  apply Filter.Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact (ContinuousLinearMap.apply ℂ E v).continuous.comp (K.move_continuous hs)

end Nondegenerate
end ChargeLimit.Heat
