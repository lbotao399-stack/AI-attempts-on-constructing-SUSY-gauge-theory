import TargetThinQuotient.Thin

/-! Express the two thin residuals and the equation columns with actual word polynomials only. A common lower component works on every member of the spectator list. -/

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
def discarded (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (P : Word V → Prop) (D : SumOf V) : Prop :=
  ∃ Y, uses P Y ∧ equal W θ L D Y

theorem discarded_mem (r : realizes W θ ρ) (h : discarded W θ L P D) :
    read ρ L D ∈ columnSpan ρ L P := by
  obtain ⟨Y,b,g⟩ := h
  rw [read_eq r g]
  exact read_mem _ _ b

def measuredCell (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (P : Word V → Prop) (u : I₁ → B) (n : I₂ → B)
    (T : B → SumOf V) (z : SumOf V) (δ κ Q R : ℝ) : Prop :=
  (∀ i, ∃ e, ‖e‖ ≤ δ ∧ residual W θ L P (T (u i + e)) κ) ∧
  (∀ i, ∃ e, ‖e‖ ≤ δ ∧ discarded W θ L P (T (n i + e))) ∧
  ∃ y, ‖y‖ ≤ Q * R ∧ residual W θ L P (z ++ scale (-1) (T y)) (κ * R)

theorem compare (r : realizes W θ ρ) (lin : linear W θ L T)
    (g : measuredCell W θ L P u n T E δ κ Q R) (p : 0 ≤ κ) (b : 0 ≤ R) :
    comparison (columnSpan ρ L P) u n (realizeMap r lin) (read ρ L E) δ κ Q R := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · obtain ⟨e,h,t⟩ := g.1 i
    exact ⟨e,h,residual_bound r t p⟩
  · obtain ⟨e,h,t⟩ := g.2.1 i
    exact ⟨e,h,discarded_mem r t⟩
  · obtain ⟨y,h,t⟩ := g.2.2
    refine ⟨y,h,?_⟩
    have q := residual_bound r t (mul_nonneg p b)
    rw [read_add,read_scale,neg_one_smul,←sub_eq_add_neg] at q
    exact q

end
end TargetThinQuotient

#print axioms TargetThinQuotient.discarded
#print axioms TargetThinQuotient.discarded_mem
#print axioms TargetThinQuotient.measuredCell
#print axioms TargetThinQuotient.compare
