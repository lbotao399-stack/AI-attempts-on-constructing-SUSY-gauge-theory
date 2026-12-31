import OriginalFields.Span

/-! Finite reflection orbits for any given list of labels. -/
noncomputable section
namespace OriginalFields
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def uses (𝓐 : Finset Label) (w : Word) : Prop := ∀ p ∈ w, p.1 ∈ 𝓐

theorem finitely_generated (g : Conventions D) (𝓐 : Finset Label) :
    ∃ B : Finset Label, StripBound.Family D B ∧
      ∀ V ∈ 𝓐, V ∈ Submodule.span ℂ (B : Set Label) := by
  classical
  have x (V : Label) : V ∈ Submodule.span ℂ D.G := by rw [g.span]; exact Submodule.mem_top
  choose T a b using fun V => Submodule.mem_span_finite_of_mem_span (x V)
  have e : ∀ V ∈ 𝓐.biUnion T, V ∈ D.G := by
    intro V hV
    obtain ⟨U,_,j⟩ := Finset.mem_biUnion.mp hV
    exact a U j
  obtain ⟨B,u,hB⟩ := StripBound.enlarge g e
  refine ⟨B,hB,fun V hV => Submodule.span_mono ?_ (b V)⟩
  exact fun U hU => u (Finset.mem_biUnion.mpr ⟨V,hV,hU⟩)

theorem uses_list (w : Word) : ∃ 𝓐 : Finset Label, uses 𝓐 w := by
  classical
  exact ⟨(w.map Prod.fst).toFinset,fun _ hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp)⟩

theorem uses_family (W : Fin k → Word) : ∃ 𝓐 : Finset Label, ∀ j, uses 𝓐 (W j) := by
  classical
  choose A h using fun j => uses_list (W j)
  exact ⟨Finset.univ.biUnion A,fun j p hp =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h j p hp⟩⟩

theorem uses.pushed_mem (a : uses 𝓐 w) (t : ℝ) : uses 𝓐 (pushed t w) := by
  intro p hp
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp hp
  exact a q h

#print axioms OriginalFields.uses
#print axioms OriginalFields.finitely_generated
#print axioms OriginalFields.uses_list
#print axioms OriginalFields.uses_family
#print axioms OriginalFields.uses.pushed_mem

end OriginalFields
end
