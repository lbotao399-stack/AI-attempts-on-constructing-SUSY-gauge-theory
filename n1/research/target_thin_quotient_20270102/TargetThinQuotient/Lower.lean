import TargetThinQuotient.Infimum

/-! Specialize the quotient to the actual lower words, the fixed region and the full list of spectators. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable [AddCommGroup V] [Module ℂ V] {A : ℕ → Set V}
  {U : Set Space} {k : ℕ} {f : Test} {v : V} {E : SumOf V}
def lower (A : ℕ → Set V) (k : ℕ) (U : Set Space) (w : Word V) : Prop :=
  Inside (lowerSpan A k) U w ∧ w.length ≤ 4

abbrev LocalSpace (ρ : Word V → H) (L : List (Word V)) (A : ℕ → Set V)
    (k : ℕ) (U : Set Space) := SpaceOf ρ L (lower A k U)

def slot (ρ : Word V → H) (L : List (Word V)) (A : ℕ → Set V)
    (k : ℕ) (U : Set Space) (v : V) (f : Test) : LocalSpace ρ L A k U :=
  project ρ L (lower A k U) (batch ρ L [(v,f)])

theorem uniform (r : realizes W θ ρ) (a : above U)
    (c : HasCompactSupport f) (s : tsupport f ⊆ U) (u : ∀ w ∈ L, usable A U w)
    (b : uses (lower A k U) E) {B : ℝ} (p : 0 ≤ B) :
    ‖batch ρ L [(v,f)] - read ρ L E‖ ≤ B ↔
      ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ B := by
  rw [pi_norm_le_iff_of_nonneg p]
  constructor
  · intro h w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    rw [measured r (error_future a c s b (u _ (L.get_mem i))),error_eq]
    exact h i
  · intro h i
    have e := h _ (L.get_mem i)
    rwa [measured r (error_future a c s b (u _ (L.get_mem i))),error_eq] at e

end
end TargetThinQuotient

#print axioms TargetThinQuotient.lower
#print axioms TargetThinQuotient.LocalSpace
#print axioms TargetThinQuotient.slot
#print axioms TargetThinQuotient.uniform
