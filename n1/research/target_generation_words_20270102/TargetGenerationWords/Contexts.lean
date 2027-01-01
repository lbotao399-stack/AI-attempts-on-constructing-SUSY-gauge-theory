import TargetGenerationWords.Pullback

/-! Change a simultaneous right-spectator approximation into the original two-sided approximation. No parity projection of the approximating combination occurs. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
variable {U : Set Space} {M : Submodule ℂ V}

abbrev Context (α : Type) := Word α × Word α

def read {α : Type} (T : Word α → ℂ) (q : Context α) (v : Word α) :=
  T (q.1 ++ v ++ q.2)

def poly {α : Type} (T : Word α → ℂ) (q : Context α) (E : SumOf α) :=
  (E.map fun t => t.1 * read T q t.2).sum

def generated (W : Word V → ℂ) (M : Submodule ℂ V) (v : V) : Prop :=
  ∀ (f : Test) (U : Set Space), HasCompactSupport f → IsOpen U → tsupport f ⊆ U →
    ∀ L : List (Context V), (∀ q ∈ L, Beside U (q.1 ++ q.2)) → ∀ ε : ℝ, 0 < ε →
      ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2) ∧
        ∀ q ∈ L, ‖read W q [(v,f)] - poly W q E‖ ≤ ε

def after (o : Ops V) (q : Context V) := q.2 ++ signs o q.1

theorem beside_after (o : Ops V) {q : Context V} (b : Beside U (q.1 ++ q.2)) :
    Beside U (after o q) := by
  constructor
  · apply by_tests b.1
    simp only [after,List.map_append,signs_tests]
    exact List.perm_append_comm
  · intro e he
    rcases List.mem_append.mp he with he|he
    · exact b.2 _ (List.mem_append_right _ he)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact b.2 y (List.mem_append_left _ hy)

theorem both_sides (h : PeriodicLaws o d S) (l : Limits S W) {v : V}
    (k : rightApprox W M v) : generated W M v := by
  intro f U hc ho hu L b ε ep
  have bp : ∀ w ∈ L.map (after o), Beside U w := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    exact beside_after _ (b q hq)
  obtain ⟨E,i,z⟩ := k _ _ hc ho hu _ bp _ ep
  refine ⟨E,i,fun q hq => ?_⟩
  have a := single (M := ⊤) (v := v) hc hu Submodule.mem_top
  have t : poly W q E = (E.map fun t => t.1 * W (t.2 ++ after o q)).sum := by
    unfold poly
    congr 1
    exact List.map_congr_left fun e he => congrArg (e.1 * ·)
      (sandwich h l (Lower.Passage.insertWord (b q hq) (i e he)))
  rw [t,read,sandwich h l (Lower.Passage.insertWord (b q hq) a)]
  exact z _ (List.mem_map_of_mem hq)

theorem scalar (h : PeriodicLaws o d S) (l : Limits S W) {θ : Word V → Word V}
    (p : OS W θ) {v : V} (k : ket W θ M v) : generated W M v :=
  both_sides h l (to_right (laws h l) p k)

theorem all_letters (H : ∀ v, generated W M v) : Approximated W M := by
  intro v f U hc ho hu L b ε ep
  obtain ⟨E,i,z⟩ := H v f U hc ho hu L b ε ep
  exact ⟨E,i,fun q hq => by simpa [read,poly] using z q hq⟩

theorem from_kets (h : PeriodicLaws o d S) (l : Limits S W)
    (k : ∀ v, ket W (thetaPlus o) M v) : Approximated W M :=
  all_letters fun v => scalar h l (oriented h l) (k v)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.Context
#print axioms TargetGenerationWords.read
#print axioms TargetGenerationWords.poly
#print axioms TargetGenerationWords.generated
#print axioms TargetGenerationWords.after
#print axioms TargetGenerationWords.beside_after
#print axioms TargetGenerationWords.both_sides
#print axioms TargetGenerationWords.scalar
#print axioms TargetGenerationWords.all_letters
#print axioms TargetGenerationWords.from_kets
