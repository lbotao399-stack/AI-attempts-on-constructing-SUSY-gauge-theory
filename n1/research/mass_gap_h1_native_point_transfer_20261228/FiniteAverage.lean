import D4Bridge.RotationHull

/-! A continuous compact orbit has closed convex hull. Its barycentre uses at most one more sample than the real dimension. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ D]
    {f : G → D}

theorem compact_hull (hf : Continuous f) : IsClosed (convexHull ℝ (Set.range f)) := by
  let s := Finset.range (Module.finrank ℝ D + 2)
  have h : convexHull ℝ (Set.range f) = ⋃ n ∈ s, orbitHull f n := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · intro hx
      obtain ⟨n,hn,hm⟩ := hull_cover f hx
      exact ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hm⟩
    · rintro ⟨n,_,hm⟩
      exact hull_inside f n hm
  rw [h]
  apply isClosed_biUnion_finset
  intro n _
  refine IsCompact.isClosed (isCompact_range ?_)
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (hf.comp ((continuous_apply i).comp continuous_snd))

theorem finite_integral [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    (hf : Continuous f) (hint : Integrable f μ) :
    ∃ (n : ℕ) (_ : n ≤ Module.finrank ℝ D + 1) (g : Fin n → G) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • f (g i)) = ∫ a, f a ∂μ := by
  have hx := (convex_convexHull ℝ (Set.range f)).integral_mem (compact_hull hf)
    (Eventually.of_forall fun a => subset_convexHull ℝ _ (Set.mem_range_self a)) hint
  obtain ⟨ι,fi,z,w,hs,hi,hw,he,hz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := fi
  have ne : Nonempty ι := by
    by_contra h
    letI : IsEmpty ι := not_nonempty_iff.mp h
    exact zero_ne_one ((Finset.sum_of_isEmpty (f := w) (s := Finset.univ)).symm.trans he)
  letI := ne
  have hn : Fintype.card ι ≤ Module.finrank ℝ D + 1 := by
    rw [← hi.finrank_vectorSpan_add_one]
    exact Nat.add_le_add_right (Submodule.finrank_le _) 1
  choose v hv using (fun i => (show ∃ g, f g = z i from hs (Set.mem_range_self i)))
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hn,fun i => v (e i), fun i => w (e i),fun i => hw _,(e.sum_comp w).trans he,?_⟩
  simp_rw [hv]
  exact (e.sum_comp (fun i => w i • z i)).trans hz

#print axioms XuGap.NativeSchwartz.compact_hull
#print axioms XuGap.NativeSchwartz.finite_integral
end XuGap.NativeSchwartz
