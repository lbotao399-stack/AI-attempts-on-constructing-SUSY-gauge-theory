import TargetGenerationWords.Product

/-! Transitivity through an arbitrary intermediate span. Apply the lower-word theorem only after the outer approximation has been selected. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
theorem collapse {K : Submodule ℂ V} {v : V}
    (a : generated W K v) (b : ∀ x ∈ K, generated W M x) : generated W M v := by
  refine (generated_iff _).mpr fun f D hc ho sub => approximate ?_
  intro L h ε ep
  obtain ⟨E,i,z⟩ := a f D hc ho sub L h ε ep
  refine ⟨fun q => poly W q E,expand E id ?_,z⟩
  intro t ht
  obtain ⟨d,j,k⟩ := i t ht
  exact lower_word ho ⟨d,k⟩ fun e he => b _ (j e he)

theorem span (s : Words.SmearedLaws W) {A : Set V} (a : ∀ v ∈ A, generated W M v)
    {v : V} (hv : v ∈ Submodule.span ℂ A) : generated W M v := by
  induction hv using Submodule.span_induction with
  | mem x h => exact a x h
  | zero => exact low M.zero_mem
  | add x y _ _ hx hy => simpa using combine s 1 hx hy
  | smul r x _ hx => simpa using combine s r hx (low M.zero_mem)

def lowerSpan (A : ℕ → Set V) (k : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (⋃ j < k, A j)

theorem descend (s : Words.SmearedLaws W) {A : ℕ → Set V} {m : ℕ}
    (base : ∀ k < m, A k ⊆ M)
    (step : ∀ k ≥ m, ∀ v ∈ A k, generated W (lowerSpan A k) v) :
    ∀ k, ∀ v ∈ A k, generated W M v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv
    rcases lt_or_ge k m with h|h
    · exact low (base k h hv)
    apply collapse (step k h v hv)
    intro x hx
    apply span s _ hx
    intro y hy
    obtain ⟨j,hj,a⟩ := Set.mem_iUnion₂.mp hy
    exact ih j hj _ a

end
end TargetGenerationWords

#print axioms TargetGenerationWords.collapse
#print axioms TargetGenerationWords.span
#print axioms TargetGenerationWords.lowerSpan
#print axioms TargetGenerationWords.descend
