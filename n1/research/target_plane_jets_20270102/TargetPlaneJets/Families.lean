import TargetPlaneJets.Spatial
import TargetGradedClusters.Schwartz

/-! Schwartz continuity of smooth test families with a fixed compact support, with the support imposed only on the original test. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
variable {P E G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
omit [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem fixed_uniform [ProperSpace P] {S : Set E} (c : IsCompact S) (g : P → E → G)
    (h : Continuous (Function.uncurry g)) (s : ∀ p, tsupport (g p) ⊆ S) (u : P) :
    TendstoUniformly g (g u) (𝓝 u) := by
  have l := ((isCompact_closedBall u 1).prod c).uniformContinuousOn_of_continuous
    h.continuousOn
  rw [Metric.tendstoUniformly_iff]
  intro ε e
  obtain ⟨δ,d,m⟩ := Metric.uniformContinuousOn_iff.mp l ε e
  filter_upwards [Metric.ball_mem_nhds u (lt_min zero_lt_one d)] with p hp
  intro x
  have a : dist p u < 1 ∧ dist p u < δ := lt_min_iff.mp hp
  by_cases hx : x ∈ S
  · apply m (x := (u,x)) (y := (p,x)) ⟨Metric.mem_closedBall_self zero_le_one,hx⟩
      ⟨a.1.le,hx⟩
    simpa [Prod.dist_eq,dist_comm u p,d] using And.intro a.2 d
  have z (v : P) := image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (g v) from fun l => hx (s v l))
  simpa [z]

theorem test_continuous [ProperSpace P] {S : Set E} (c : IsCompact S)
    (F : P → 𝓢(E, ℂ)) (h : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (s : ∀ p, tsupport ⇑(F p) ⊆ S) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  apply TargetGradedClusters.to_schwartz c
  · intro a
    refine closure_minimal ?_ c.isClosed
    intro x hx
    by_contra n
    have r (v : P) := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport ⇑(F v) from fun l => n (s v l))
    exact hx (by change F a x - F u x = 0; rw [r,r,sub_zero])
  intro k
  exact fixed_uniform c _ (spatial_jets (fun t => ⇑(F t)) h k).continuous
    (fun v => (tsupport_iteratedFDeriv_subset k).trans (s v)) u

end
end TargetPlaneJets

#print axioms TargetPlaneJets.fixed_uniform
#print axioms TargetPlaneJets.test_continuous
