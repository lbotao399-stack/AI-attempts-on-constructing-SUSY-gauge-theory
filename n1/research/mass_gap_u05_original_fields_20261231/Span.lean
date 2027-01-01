import OriginalFields.Rows

/-! A finite set of generators suffices for all words in its span. -/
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

theorem span_slot (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (i : ℕ) (μ : Fin 4)
    (u v : Word) (φ : Test) (S : Submodule ℂ ProbePair)
    (a : ∀ y ∈ G, rowPair (plainKernel D i μ) (u ++ (y,φ) :: v) ∈ S) (x : Label) (hx : x ∈ Submodule.span ℂ G) :
    rowPair (plainKernel D i μ) (u ++ (x,φ) :: v) ∈ S := by
  let T : Label →ₗ[ℂ] ProbePair := {
    toFun := fun y => rowPair (plainKernel D i μ) (u ++ (y,φ) :: v)
    map_add' := fun x y => pair_add h i μ u v x y φ
    map_smul' := fun s x => pair_smul h i μ u v s x φ }
  have b : Submodule.span ℂ G ≤ S.comap T :=
    Submodule.span_le.mpr fun y hy => a y hy
  exact b hx

theorem span_rows (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (v : Word) (e : ∀ p ∈ v, p.1 ∈ Submodule.span ℂ G) (u : Word)
    (l : ∀ p ∈ u, p.1 ∈ G) (a : Strict tr i μ δ Set.univ (u ++ v)) :
    rowPair (plainKernel D i μ) (u ++ v) ∈ rowSpace (plainKernel D i μ) (Strict tr i μ δ G) := by
  induction v generalizing u with
  | nil =>
    rw [List.append_nil] at a ⊢
    exact Submodule.subset_span ⟨u,⟨l,a.2⟩,rfl⟩
  | cons p v ih =>
    rcases p with ⟨x,φ⟩
    refine span_slot h i μ u v φ _ ?_ x (e _ (List.mem_cons_self))
    intro y hy
    have t := relabel a (slot_map u v y x φ)
    have b : ∀ p ∈ u ++ [(y,φ)], p.1 ∈ G := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact l p hp
      · rw [List.mem_singleton.mp hp]
        exact hy
    simpa only [List.append_assoc,List.singleton_append] using
      ih (fun p hp => e _ (List.mem_cons_of_mem _ hp)) (u ++ [(y,φ)]) b (by simpa only [List.append_assoc,List.singleton_append] using t)

#print axioms OriginalFields.span_slot
#print axioms OriginalFields.span_rows

end OriginalFields
end
