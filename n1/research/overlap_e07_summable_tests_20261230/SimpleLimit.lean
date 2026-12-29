import SimpleBound
import VectorLimit
import VariationLimits

/-!
# From uniform errors of simple functions to vector measures
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


variable [CompleteSpace V] [NormedSpace ℂ V]

theorem simple_limit {m : VectorMeasure W V} {b c : ℝ} (hm : VariationBound m b)
    (hc : 0 ≤ c) {f : W → ℂ} {s : ℕ → SimpleFunc W ℂ}
    (hs : ∀ n w, ‖s n w‖ ≤ c) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 0)) (he : ∀ n w, ‖f w - s n w‖ ≤ u n) :
    ∃ g : VectorMeasure W V, VariationBound g (c*b) ∧
      ∀ E, Tendsto (fun n => simpleAction m (s n) E) atTop (𝓝 (g E)) := by
  let a := fun n => simpleAction m (s n)
  have near (i j : ℕ) (E : Set W) : dist (a i E) (a j E) ≤ (u i + u j)*b := by
    refine hm.simple_dist _ _ (add_nonneg (hu _) (hu _)) (fun w => ?_) E
    rw [← dist_eq_norm]
    refine (dist_triangle_left _ _ (f w)).trans ?_
    simp only [dist_eq_norm]
    exact add_le_add (he i w) (he j w)
  have hb : Tendsto (fun i => u i*b) atTop (𝓝 0) := by simpa using hl.mul_const b
  have ca (E : Set W) : CauchySeq (fun n => a n E) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (half_pos hp)))
    refine ⟨N,fun i hi j hj => (near i j E).trans_lt ?_⟩
    rw [add_mul]
    exact (add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε)
  choose g hg using fun E => cauchySeq_tendsto_of_complete (ca E)
  have bound (i : ℕ) (E : Set W) : dist (a i E) (g E) ≤ u i*b := by
    have h : Tendsto (fun j => (u i + u j)*b) atTop (𝓝 (u i*b)) := by
      simpa using (hl.const_add (u i)).mul_const b
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hg E)) h
      (Eventually.of_forall fun j => near i j E)
  obtain ⟨z,hz⟩ := vector_limit (l := atTop) a g fun ε hp =>
    (hb.eventually (gt_mem_nhds hp)).mono fun i hi E => (bound i E).trans_lt hi
  have pt (E : Set W) : Tendsto (fun i => a i E) atTop (𝓝 (z E)) := hz E ▸ hg E
  exact ⟨z,bound_limit tendsto_const_nhds (fun i => hm.simple _ hc (hs i)) pt,pt⟩

#print axioms E07.Review.simple_limit
end E07.Review
