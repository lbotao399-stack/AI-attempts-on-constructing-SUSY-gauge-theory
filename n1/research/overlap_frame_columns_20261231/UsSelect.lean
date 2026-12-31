import UsCompact

/-!
# A fixed finite sample chosen before the coordinate changes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {h : LabelRotations T} {N : ℕ} {F : Frame freeM T}

theorem sample_exists (h : LabelRotations T) (N : ℕ) [FiniteDimensional ℂ (T.dim N)] :
    ∃ s : Finset CompactPair, Covers h N s ∧ s.card ≤ finrank ℂ (ActionSpace T N) := by
  classical
  let v : CompactPair → ActionSpace T N := fun k => together h N k.val
  obtain ⟨t,b,e,u,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range v)
  choose r a using fun x : ↥t => (show ∃ k, v k = x.val from b x.property)
  let s : Finset CompactPair := Finset.univ.image r
  refine ⟨s,?_,?_⟩
  · intro g
    have x : together h N g ∈ Submodule.span ℂ (Set.range v) := compact_span h g
    rw [← u] at x
    refine Submodule.span_mono ?_ x
    intro y hy
    exact ⟨r ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),a ⟨y,hy⟩⟩
  · have q : s.card ≤ t.card := by
      simpa only [Finset.card_univ,Fintype.card_coe] using
        (Finset.card_image_le (s := Finset.univ) (f := r))
    exact q.trans (e.le.trans (Submodule.finrank_le _))

def sample (h : LabelRotations T) (N : ℕ) [FiniteDimensional ℂ (T.dim N)] : Finset CompactPair :=
  Classical.choose (sample_exists h N)

theorem sample_covers (h : LabelRotations T) (N : ℕ) [FiniteDimensional ℂ (T.dim N)] :
    Covers h N (sample h N) :=
  (Classical.choose_spec (sample_exists h N)).1

#print axioms FrameRotation.sample_exists
#print axioms FrameRotation.sample
#print axioms FrameRotation.sample_covers
end FrameRotation
