import TargetGenerationWords.Roster
import TargetReconstruction.MomentumFromLower
import TargetReconstruction.NullFromLower

/-! From the simultaneous estimate on primary fields to the original momentum and null-field clauses. These two conclusions are used only after approximation. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
variable {o : Ops V} {p : ℕ → ℝ} {S : ℕ → Word V → ℂ}
theorem primary_generation (h : PeriodicLaws o p S) (l : Limits S W) (m : moves W d)
    (b : covered W d A) (base : ∀ k < 10, A k ⊆ M)
    {θ : Word V → Word V} (os : OS W θ) (est : original W θ A) : Approximated W M := by
  apply cover_words (laws h l) m _ b
  exact descend (laws h l) base fun _ hk _ hv =>
    both_sides h l (full_estimate (laws h l) m b os est hk hv)

theorem schedule (h : PeriodicLaws o p S) (l : Limits S W) (m : moves W d)
    (b : covered W d A) (base : ∀ k < 10, A k ⊆ M)
    (est : original W (thetaPlus o) A) : Approximated W M :=
  primary_generation h l m b base (oriented h l) est

theorem after_generation (h : PeriodicLaws o p S) (l : Limits S W)
    (g : Approximated W M) (mom : MomentumOn W M) :
    WordLaws W S ∧ ∀ v, NullOn W M v → NullOn W ⊤ v ∧ IsNull (pointsOf W) v := by
  have a : WordLaws W S := ⟨l,momentumFromLower V o W p S h l M mom g⟩
  exact ⟨a,nullFromLower V o W p S h a M g⟩

theorem lower_to_all (h : PeriodicLaws o p S) (l : Limits S W) (m : moves W d)
    (b : covered W d A) (base : ∀ k < 10, A k ⊆ M)
    (est : original W (thetaPlus o) A) (mom : MomentumOn W M) :
    Approximated W M ∧ WordLaws W S ∧
      ∀ v, NullOn W M v → NullOn W ⊤ v ∧ IsNull (pointsOf W) v := by
  have g := schedule h l m b base est
  exact ⟨g,after_generation h l g mom⟩

end
end TargetGenerationWords

#print axioms TargetGenerationWords.primary_generation
#print axioms TargetGenerationWords.schedule
#print axioms TargetGenerationWords.after_generation
#print axioms TargetGenerationWords.lower_to_all
