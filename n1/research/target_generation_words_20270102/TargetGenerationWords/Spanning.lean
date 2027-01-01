import TargetGenerationWords.Derivatives
import TargetReconstruction.Statements.NullFromLower

/-! A word-null error is harmless. A low-label null test alone cannot be used at this stage since the promotion of that test requires the conclusion. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
theorem negligible {v : V} (b : NullOn W ⊤ v) : generated W M v := by
  intro f D hc _ sub L h ε ep
  refine ⟨[],by simp,fun q hq => ?_⟩
  have i := single (M := ⊤) (v := v) hc sub Submodule.mem_top
  have z := b q.1 q.2 f (fun _ _ => Submodule.mem_top)
    (by simpa using Lower.Passage.insertWord (h q hq) i)
  simpa [poly,read,z] using ep.le

theorem indistinguishable (s : Words.SmearedLaws W) {v x : V}
    (err : NullOn W ⊤ (v-x)) (a : generated W M x) : generated W M v := by
  simpa using combine s 1 (negligible err) a

def covered (W : Word V → ℂ) (d : Fin 4 → V →ₗ[ℂ] V) (A : ℕ → Set V) : Prop :=
  ∀ v, ∃ x ∈ jetSpan d A, NullOn W ⊤ (v-x)

theorem covered_of_top (s : Words.SmearedLaws W) (e : jetSpan d A = ⊤) :
    covered W d A := by
  intro v
  refine ⟨v,by rw [e];exact Submodule.mem_top,?_⟩
  intro a b f _ h
  change insertLabel s h (v - v) = 0
  rw [map_sub,sub_self]

theorem cover_words (s : Words.SmearedLaws W) (a : moves W d)
    (g : ∀ k, ∀ v ∈ A k, generated W M v) (p : covered W d A) : Approximated W M := by
  refine all_letters fun v => ?_
  obtain ⟨x,hx,e⟩ := p v
  exact indistinguishable s e (through_jets s a g hx)

variable {o : Ops V} {S : ℕ → Word V → ℂ} {p : ℕ → ℝ}

theorem by_jets (h : PeriodicLaws o p S) (l : Limits S W) (m : moves W d)
    (base : ∀ k < 10, A k ⊆ M) (estimate : high W (thetaPlus o) A)
    (all : covered W d A) : Approximated W M :=
  cover_words (laws h l) m (by_dimension h l (oriented h l) base estimate) all

end
end TargetGenerationWords

#print axioms TargetGenerationWords.negligible
#print axioms TargetGenerationWords.indistinguishable
#print axioms TargetGenerationWords.covered
#print axioms TargetGenerationWords.covered_of_top
#print axioms TargetGenerationWords.cover_words
#print axioms TargetGenerationWords.by_jets
