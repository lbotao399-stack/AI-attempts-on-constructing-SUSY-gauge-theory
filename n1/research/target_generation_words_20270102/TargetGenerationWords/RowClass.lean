import TargetGenerationWords.RowSlot

/-! Span of spectator readings in a fixed position, over all compact probes that fit there. Successive derivatives may shrink the support. -/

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
def tested (W : Word V → ℂ) (U : Set Space) (K : Submodule ℂ (Word V → ℂ))
    (p s : Word V) (x : V) : Prop :=
  ∀ f, safe U (p ++ (x,f) :: s) → row W U (p ++ (x,f) :: s) ∈ K

theorem row_combine (a : Words.SmearedLaws W) {y : V} (z : ℂ)
    (h : tested W U K p s x) (g : tested W U K p s y) :
    tested W U K p s (z • x + y) := by
  intro f hf
  rw [row_linear a hf z x y]
  exact K.add_mem (K.smul_mem _ (h f (reduce_support hf Set.Subset.rfl)))
    (g f (reduce_support hf Set.Subset.rfl))

theorem row_zero (a : Words.SmearedLaws W) : tested W U K p s 0 := by
  intro f hf
  have e : row W U (p ++ (0,f) :: s) = 0 := by
    have z := row_linear a hf 1 0 0
    simpa using z.symm
  rw [e]
  exact K.zero_mem

theorem row_jet (a : moves W d) (b : tested W U K p s x) (r : List (Fin 4)) :
    tested W U K p s (jet d r x) := by
  induction r with
  | nil => exact b
  | cons μ r ih =>
    intro f hf
    change row W U (p ++ (d μ (jet d r x),f) :: s) ∈ K
    rw [row_move a hf]
    apply K.neg_mem
    exact ih _ (reduce_support hf (TargetProductBridge.tsupport_partialDeriv_subset _ _))

theorem row_full (a : Words.SmearedLaws W) (m : moves W d) (b : covered W d A)
    (h : ∀ y ∈ ⋃ j, A j, tested W U K p s y) (v : V) :
    tested W U K p s v := by
  obtain ⟨y,hy,e⟩ := b v
  have g : tested W U K p s y := by
    clear e
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,q,hq,r,rfl⟩ := hz
      exact row_jet m (h q (Set.mem_iUnion.mpr ⟨j,hq⟩)) r
    | zero => exact row_zero a
    | add u t _ _ hu ht => simpa using row_combine a 1 hu ht
    | smul c u _ hu => simpa using row_combine a c hu (row_zero a)
  have n : tested W U K p s (v-y) := fun _ hf => by rw [row_null hf e]; exact K.zero_mem
  simpa using row_combine a 1 n g

end
end TargetGenerationWords

#print axioms TargetGenerationWords.tested
#print axioms TargetGenerationWords.row_combine
#print axioms TargetGenerationWords.row_zero
#print axioms TargetGenerationWords.row_jet
#print axioms TargetGenerationWords.row_full
