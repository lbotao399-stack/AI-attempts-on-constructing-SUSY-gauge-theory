import MeasureBound

/-!
# Uniform setwise convergence preserves countable additivity
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

theorem vector_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (a : ι → VectorMeasure W V) (g : Set W → V)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ E, dist (a i E) (g E) < ε) :
    ∃ m : VectorMeasure W V, ∀ E, m E = g E := by
  have pt (E : Set W) : Tendsto (fun i => a i E) l (𝓝 (g E)) :=
    Metric.tendsto_nhds.mpr fun ε he => (h ε he).mono (fun _ hi => hi E)
  have empty : g ∅ = 0 :=
    tendsto_nhds_unique (pt ∅) (by simp)
  have bad {E : Set W} (e : ¬MeasurableSet E) : g E = 0 :=
    tendsto_nhds_unique (pt E) (by simp [fun i => (a i).not_measurable e])
  refine ⟨⟨g,empty,fun _ => bad,?_⟩,fun _ => rfl⟩
  intro f hf hd
  have sum (s : Finset ℕ) : ∑ j ∈ s, g (f j) = g (⋃ j ∈ s, f j) := by
    have t := tendsto_finset_sum s (fun j _ => pt (f j))
    have eq (i : ι) := sum_cells (a i) s f (fun j _ => hf j) (hd.set_pairwise _)
    simp_rw [eq] at t
    exact tendsto_nhds_unique t (pt _)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨i,hi⟩ := (h (ε/3) (by positivity)).exists
  have est := Metric.tendsto_nhds.mp ((a i).m_iUnion hf hd) (ε/3) (by positivity)
  filter_upwards [est] with s hs
  rw [sum s]
  rw [sum_cells _ s f (fun j _ => hf j) (hd.set_pairwise _)] at hs
  have t := dist_triangle4 (g (⋃ j ∈ s, f j)) (a i (⋃ j ∈ s, f j))
    (a i (⋃ j, f j)) (g (⋃ j, f j))
  linarith only [t,hs,hi (⋃ j, f j),hi (⋃ j ∈ s, f j),dist_comm (g (⋃ j ∈ s, f j)) (a i (⋃ j ∈ s, f j))]

#print axioms E07.Review.vector_limit
end E07.Review
