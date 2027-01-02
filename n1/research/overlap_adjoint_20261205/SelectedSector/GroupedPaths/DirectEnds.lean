import GroupedPaths.DressedBounds

/-! One inverse, two actual target columns and a single projected range. The free graph cancellation is an equality between the lower solved column and the direct complementary projection. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

variable {V : Transfer Ω F G J} {P₀ : Ω → Matrix (F ⊕ G) (F ⊕ G) ℂ}
    {R₀ A₀ : Ω → Matrix J (F ⊕ G) ℂ} {D : Ω → Matrix (F ⊕ G) J ℂ}
    {AF₀ : Ω → Matrix J F ℂ} {AG₀ : Ω → Matrix J G ℂ}
    {WF : Ω → Matrix (F ⊕ G) F ℂ} {WG : Ω → Matrix (F ⊕ G) G ℂ}
    {e r : ℝ}

omit [DecidableEq F] [DecidableEq G] [DecidableEq J] in
theorem Admits.transpose {Z : Ω → Matrix F G ℂ} {b : ℝ} (h : Admits α Z b) :
    Admits α (fun x => (Z x)ᵀ) b := by
  obtain ⟨A,c,u⟩ := h
  refine ⟨A.transpose, Paths.transpose_both c, fun x => ?_⟩
  rw [Paths.transpose_read, u]

omit [DecidableEq F] [Fintype J] [DecidableEq J] in
theorem free_graph_error (p : LiftBounds α t δ V.projection P₀)
    (eq : ∀ x, (WG x).toRows₂ = (P₀ x).toBlocks₂₂) :
    Admits α (fun x => 1 - V.H x - (WG x).toRows₂) (δ*t^4) := by
  refine p.error.split.2.transpose.split.2.transpose.congr (fun x => ?_)
  rw [eq]
  rfl

theorem CompressionData.end_bounds (data : CompressionData α t δ V P₀ R₀ A₀ D)
    (ht : SmallChart t δ) (ha : 0 ≤ α)
    (f : ColumnData α t δ P₀ A₀ V.AF AF₀ WF) (g : ColumnData α t δ P₀ A₀ V.AG AG₀ WG)
    (particle : Directional α (fun x => (WF x).toRows₂) r e)
    (hole : Directional α (fun x => (WG x).toRows₁) e r)
    (eq : ∀ x, (WG x).toRows₂ = (P₀ x).toBlocks₂₂) :
    ∃ C, Resolves V.projection V.compressed C ∧ Admits α C (4*t^5) ∧ EndBounds α t δ e r V C := by
  obtain ⟨C, inv, c⟩ := data.inverse ht ha
  have a := data.error ht ha
  have cf := f.solve ht ha data.proj a inv c
  have cg := g.solve ht ha data.proj a inv c
  obtain ⟨m, mc⟩ := internal_cap ht ha data.graph f.lift cf
  exact ⟨C, inv, c, fun x => (inv.ends x).1, m, mc,
    directed_end ht ha particle (column_split cf).2,
    hole_cap ht ha inv data.graph g.lift cg hole,
    graph_cap ht ha inv (free_graph_error data.proj eq) cg⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Admits.transpose
#print axioms XuGap.GroupedPaths.free_graph_error
#print axioms XuGap.GroupedPaths.CompressionData.end_bounds
