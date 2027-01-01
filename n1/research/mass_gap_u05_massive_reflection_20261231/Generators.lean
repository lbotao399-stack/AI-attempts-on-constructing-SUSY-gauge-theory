import MassBridge.Family

/-! Reduce to a countable spanning subfamily of the given generators. Neither countability nor a basis hypothesis is imposed on the physical fields. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}

theorem extract_generators {G : Set Label} (h : Submodule.span ℂ G = ⊤) :
    ∃ B : Set Label, B ⊆ G ∧ B.Countable ∧ Submodule.span ℂ B = ⊤ := by
  obtain ⟨A,hA,a⟩ := label_span
  letI := hA.to_subtype
  have m : ∀ x : A, x.val ∈ Submodule.span ℂ G := by
    intro x
    rw [h]
    exact Submodule.mem_top
  choose s e u using fun x => Submodule.mem_span_finite_of_mem_span (m x)
  let B := ⋃ x : A, (s x : Set Label)
  refine ⟨B,Set.iUnion_subset e,Set.countable_iUnion fun x => (s x).finite_toSet.countable,top_unique ?_⟩
  rw [← a,Submodule.span_le]
  intro V hv
  exact Submodule.span_mono (Set.subset_iUnion (fun x : A => (s x : Set Label)) ⟨V,hv⟩)
    (u ⟨V,hv⟩)

#print axioms MassBridge.extract_generators

end MassBridge
end
