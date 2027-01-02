import TargetThinQuotient.Assemble

/-! One finite certificate at level q with the weight w, scale M, logarithmic factor Q, and original normalization folded into A. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable {D E : SumOf V} {s w : Word V} {κ : ℝ}
variable {P : Word V → Prop} {B I₁ I₂ : Type} [NormedAddCommGroup B]
    [NormedSpace ℂ B] {T : B → SumOf V} {u : I₁ → B} {n : I₂ → B}
    {δ κ₀ Q R : ℝ}
def measuredLevel (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (P : Word V → Prop) (w₀ : Word V) (u : I₁ → B) (n : I₂ → B)
    (w A M Q δ : ℝ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → B → SumOf V) (z : Fin m → SumOf V),
    (m : ℝ) ≤ A * M ^ (4 : ℝ) ∧
    discarded W θ L P ((1,w₀) :: scale (-1) (List.ofFn z).flatten) ∧
    ∀ j, linear W θ L (T j) ∧ measuredCell W θ L P u n (T j) (z j)
      δ (price M w Q) Q (gain M w A Q)

theorem grid (r : realizes W θ ρ) {w₀ : Word V} {w A M : ℝ}
    (b : measuredLevel W θ L P w₀ u n w A M Q δ)
    (a : 0 ≤ A) (p : 0 ≤ M) (q : 0 ≤ Q) :
    level (columnSpan ρ L P) (batch ρ L w₀) u n w A M Q δ := by
  obtain ⟨m,T,z,h,d,c⟩ := b
  exact ⟨m,fun j => realizeMap r (c j).1,fun j => read ρ L (z j),h,
    partition r z d,fun j => compare r (c j).1 (c j).2
      (by unfold price; positivity) (by unfold gain; positivity)⟩

end
end TargetThinQuotient

#print axioms TargetThinQuotient.measuredLevel
#print axioms TargetThinQuotient.grid
