import EnergyClaim

/-!
# A countable maximal packing of measurable pieces of positive measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem maximal (P : Set ℝ → Prop) :
    ∃ F : Set (Set ℝ), (∀ s ∈ F, P s) ∧ F.PairwiseDisjoint id ∧
      ∀ s, P s → (∀ t ∈ F, Disjoint s t) → s ∈ F := by
  let S := {F : Set (Set ℝ) | (∀ s ∈ F, P s) ∧ F.PairwiseDisjoint id}
  have k : ∃ F, Maximal (· ∈ S) F := by
    apply zorn_subset
    intro c a h
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ m => subset_sUnion_of_mem m⟩
    · rintro s ⟨F,m,u⟩
      exact (a m).1 s u
    · rintro s ⟨F,m,u⟩ t ⟨G,n,v⟩ e
      rcases h.total m n with q|q
      · exact (a n).2 (q u) v e
      · exact (a m).2 u (q v) e
  obtain ⟨F,a,d⟩ := k
  refine ⟨F,a.1,a.2,fun s j l => ?_⟩
  refine d (y := insert s F) ?_ (subset_insert _ _) (mem_insert _ _)
  constructor
  · exact forall_mem_insert.mpr ⟨j,a.1⟩
  · rintro x (rfl|hx) y (rfl|hy) e
    · exact (e rfl).elim
    · exact l _ hy
    · exact (l _ hx).symm
    · exact a.2 hx hy e

theorem small_family {F : Set (Set ℝ)}
    (a : ∀ s ∈ F, MeasurableSet s ∧ 0 < ν s) (d : F.PairwiseDisjoint id) :
    Countable F := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
    (As := fun i : F => i.val) (fun i => (a i i.2).1)
    (fun i j e => d i.2 j.2 (fun q => e (Subtype.ext q)))
  have u : (univ : Set F).Countable := h.mono fun i _ => (a i i.2).2
  exact countable_univ_iff.mp u

#print axioms GoT.Realization.maximal
#print axioms GoT.Realization.small_family
end GoT.Realization
