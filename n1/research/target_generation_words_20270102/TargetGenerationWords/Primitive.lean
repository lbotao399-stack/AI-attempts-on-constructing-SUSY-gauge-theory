import TargetGenerationWords.RowClass

/-! Every allowed spectator row belongs to the algebraic span of rows of primitive words on the same side of the same region. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
variable {p s : Word V} {x : V} {f : Test} {K : Submodule ℂ (Word V → ℂ)}
open scoped Classical
def primary {α : Type} (A : ℕ → Set α) (w : Word α) := ∀ e ∈ w, e.1 ∈ ⋃ j, A j

def usable {α : Type} (A : ℕ → Set α) (U : Set Space) (w : Word α) :=
  safe U w ∧ primary A w

def rowSpace {α : Type} (T : Word α → ℂ) (U : Set Space) (A : ℕ → Set α) :=
  Submodule.span ℂ (row T U '' {w | usable A U w})

theorem primitive_rows (a : Words.SmearedLaws W) (m : moves W d) (b : covered W d A)
    (s : Word V) {p : Word V} (k : primary A p) (h : safe U (p ++ s)) :
    row W U (p ++ s) ∈ rowSpace W U A := by
  induction s generalizing p with
  | nil =>
    exact Submodule.subset_span ⟨p ++ [],⟨h,by simpa using k⟩,rfl⟩
  | cons e s ih =>
    refine row_full a m b (p := p) (s := s) ?_ e.1 e.2 h
    intro z hz f hf
    have g : primary A (p ++ [(z,f)]) := by
      unfold primary
      exact List.forall_mem_append.mpr ⟨k,by simpa using hz⟩
    simpa using ih g (by simpa using hf)

theorem spectator_list (a : Words.SmearedLaws W) (m : moves W d) (b : covered W d A)
    {L : List (Word V)} (h : ∀ w ∈ L, safe U w) {ε : ℝ} (he : 0 < ε) :
    enough (usable A U) (row W U) L ε := by
  exact testing_list he fun w hw => primitive_rows a m b w (p := [])
    (by simp [primary]) (h w hw)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.primary
#print axioms TargetGenerationWords.usable
#print axioms TargetGenerationWords.rowSpace
#print axioms TargetGenerationWords.primitive_rows
#print axioms TargetGenerationWords.spectator_list
