import SpcClaim

/-! A countable spanning set of labels requires only finite layers and exhaustion. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable
variable {T : Theory}

theorem labels (finite : ∀ n, FiniteDimensional ℂ (T.dim n))
    (exhaust : ∀ V, ∃ n, V ∈ T.dim n) :
    ∃ s : Set T.L, s.Countable ∧ Submodule.span ℂ s = ⊤ := by
  letI := finite
  let b (n : ℕ) := Module.finBasis ℂ (T.dim n)
  let s := ⋃ n : ℕ, Set.range (fun i => (b n i : T.L))
  refine ⟨s,Set.countable_iUnion fun n => Set.countable_range _,?_⟩
  apply eq_top_iff.mpr
  intro V _
  obtain ⟨n,h⟩ := exhaust V
  let y : T.dim n := ⟨V,h⟩
  have he := congrArg (T.dim n).subtype ((b n).sum_repr y)
  rw [map_sum] at he
  change (T.dim n).subtype y ∈ Submodule.span ℂ s
  rw [← he]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,i,rfl⟩))

theorem vectors_countable {s : Set T.L} {d : Set Test}
    (hs : s.Countable) (hd : d.Countable) (k : ℕ) : (vectors T s d k).Countable := by
  letI := hs.to_subtype
  letI := hd.to_subtype
  exact Set.countable_range _

#print axioms SectorSeparable.labels
#print axioms SectorSeparable.vectors_countable
end SectorSeparable
