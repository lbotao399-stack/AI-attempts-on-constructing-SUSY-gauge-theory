import TargetGenerationWords.Placement

/-! Exact quantifiers for one letter. A replacement is selected once for the given finite list of spectator words. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
variable {U : Set Space} {M : Submodule ℂ V}

def ket (W : Word V → ℂ) (θ : Word V → Word V) (M : Submodule ℂ V) (v : V) : Prop :=
  ∀ (f : Test) (U : Set Space), HasCompactSupport f → IsOpen U → IsCompact (closure U) →
    above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, future w ∧ Beside U w) → ∀ ε : ℝ, 0 < ε →
      ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2) ∧
        ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ ε

def rightApprox (W : Word V → ℂ) (M : Submodule ℂ V) (v : V) : Prop :=
  ∀ (f : Test) (U : Set Space), HasCompactSupport f → IsOpen U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, Beside U w) → ∀ ε : ℝ, 0 < ε →
      ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2) ∧
        ∀ w ∈ L, ‖W ((v,f) :: w) - (E.map fun t => t.1 * W (t.2 ++ w)).sum‖ ≤ ε

theorem single {v : V} {f : Test} (hc : HasCompactSupport f) (a : tsupport f ⊆ U)
    (b : v ∈ M) : Inside M U [(v,f)] := by
  simpa [Inside, Disjoined, LabelsIn] using And.intro hc (And.intro b a)

theorem at_front {u w : Word V} (b : Beside U w) (z : Inside M U u) : Disjoined (u ++ w) :=
  Lower.Passage.insertWord (p := []) b z

theorem inside_future (a : above U) {u w : Word V} (b : future w) (c : Beside U w)
    (z : Inside M U u) : future (u ++ w) := by
  refine ⟨at_front c z, fun e he => ?_⟩
  rcases List.mem_append.mp he with he|he
  · exact fun x hx => a _ (subset_closure (z.2.2 e he hx))
  · exact b.2 _ he

theorem localize {θ : Word V → Word V} (H : OS W θ) {v : V} (k : ket W θ M v)
    {f : Test} (cf : HasCompactSupport f) (op : IsOpen U) (cp : IsCompact (closure U))
    (ab : above U) (sub : tsupport f ⊆ U) {L : List (Word V)}
    (bl : ∀ w ∈ L, future w ∧ Beside U w) {ε : ℝ} (ep : 0 < ε) :
    ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2) ∧
      ∀ w ∈ L, ‖W ((v,f) :: w) - (E.map fun t => t.1 * W (t.2 ++ w)).sum‖ ≤ ε := by
  obtain ⟨E,i,r⟩ := k f U cf op cp ab sub L bl ε ep
  refine ⟨E,i,fun w hw => ?_⟩
  obtain ⟨a,b⟩ := bl w hw
  have u := single (M := ⊤) (v := v) cf sub Submodule.mem_top
  exact (one_error H (inside_future ab a b u)
    (fun t ht => inside_future ab a b (i _ ht))).trans (r _ hw)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.ket
#print axioms TargetGenerationWords.rightApprox
#print axioms TargetGenerationWords.single
#print axioms TargetGenerationWords.at_front
#print axioms TargetGenerationWords.inside_future
#print axioms TargetGenerationWords.localize
