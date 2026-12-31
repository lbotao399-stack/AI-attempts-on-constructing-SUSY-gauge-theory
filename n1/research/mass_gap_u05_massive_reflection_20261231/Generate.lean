import MassBridge.Relabel

/-! Span induction at a single marked position followed by induction through the word. Each replacement preserves its test and its geometric margin. -/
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
variable {u v q : Word} {A : Set Label} {x y' : Label} {s : ℂ} {φ : Test}

theorem slot_space (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (sp : Submodule.span ℂ D.G = ⊤) (i : ℕ) (μ : Fin 4)
    (u v : Word) (φ : Test) (S : Submodule ℂ ProbePair)
    (a : ∀ y ∈ D.G, rowPair (kernel D i μ) (u ++ (y,φ) :: v) ∈ S) (x : Label) :
    rowPair (kernel D i μ) (u ++ (x,φ) :: v) ∈ S := by
  let T : Label →ₗ[ℂ] ProbePair := {
    toFun := fun y => rowPair (kernel D i μ) (u ++ (y,φ) :: v)
    map_add' := fun x y => row_add h i μ u v x y φ
    map_smul' := fun s x => row_smul h i μ u v s x φ }
  have b : Submodule.span ℂ D.G ≤ S.comap T :=
    Submodule.span_le.mpr fun y hy => a y hy
  exact b (show x ∈ Submodule.span ℂ D.G by rw [sp]; exact Submodule.mem_top)

theorem generate_rows (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (sp : Submodule.span ℂ D.G = ⊤) (v : Word) (u : Word)
    (l : ∀ p ∈ u, p.1 ∈ D.G) (a : Strict tr i μ δ Set.univ (u ++ v)) :
    rowPair (kernel D i μ) (u ++ v) ∈ rowSpace (kernel D i μ) (Strict tr i μ δ D.G) := by
  induction v generalizing u with
  | nil =>
    rw [List.append_nil] at a ⊢
    exact Submodule.subset_span ⟨u,⟨l,a.2⟩,rfl⟩
  | cons p v ih =>
    rcases p with ⟨x,φ⟩
    apply slot_space h sp
    intro y hy
    have t := relabel a (slot_map u v y x φ)
    have b : ∀ p ∈ u ++ [(y,φ)], p.1 ∈ D.G := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact l p hp
      · rw [List.mem_singleton.mp hp]
        exact hy
    simpa only [List.append_assoc,List.singleton_append] using
      ih (u ++ [(y,φ)]) b (by simpa only [List.append_assoc,List.singleton_append] using t)

#print axioms MassBridge.slot_space
#print axioms MassBridge.generate_rows

end MassBridge
end
