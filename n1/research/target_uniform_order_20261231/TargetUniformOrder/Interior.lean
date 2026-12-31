import TargetUniformOrder.Baire
import TargetUniformOrder.Point
import TargetUniformOrder.Closed

/-! Uniformity on a neighbourhood, with cutoff threshold still depending on the test. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

theorem interior_slice (hK : IsClosed K) (h : PointBounds A K) (s : Orders) :
    ∃ N : ℕ, (interior (slice A K s N)).Nonempty := by
  letI := baire hK
  letI : Nonempty (testsOn K) := ⟨⟨0,support_zero K⟩⟩
  apply nonempty_interior_of_iUnion_of_closed (closed_slice hK)
  refine eq_univ_of_forall fun f => ?_
  obtain ⟨N,hN⟩ := cover_index h f
  exact mem_iUnion.mpr ⟨N,fun m hm _ => hN m hm⟩

theorem relative_ball {F : Set (testsOn K)} (g : testsOn K) (hg : g ∈ interior F)
    (hK : IsClosed K) :
    ∃ (s : Orders) (r : ℝ), 0 < r ∧ ∀ (f : TestSpace X) (hf : f ∈ testsOn K),
      gauge s f < r → (⟨g.val - f,tsupport_sub_subset hK g.property hf⟩ : testsOn K) ∈ F := by
  replace hg := mem_interior_iff_mem_nhds.mp hg
  rw [nhds_subtype_eq_comap] at hg
  obtain ⟨U,hU,hF⟩ := mem_comap.mp hg
  have ht : Tendsto (fun f : TestSpace X => g.val - f) (𝓝 0) (𝓝 g.val) := by
    have hc : Continuous (fun f : TestSpace X => g.val - f) := continuous_const.sub continuous_id
    simpa only [sub_zero] using hc.tendsto 0
  obtain ⟨⟨s,r⟩,hr,hu⟩ :=
    (schwartz_withSeminorms ℂ X ℂ).hasBasis_zero_ball.mem_iff.mp (ht hU)
  exact ⟨s,r,hr,fun f hf he => hF (a := ⟨g.val-f,tsupport_sub_subset hK g.property hf⟩)
    (hu ((Seminorm.mem_ball_zero _).mpr he))⟩

end
end TargetReconstruction.UniformOrder
