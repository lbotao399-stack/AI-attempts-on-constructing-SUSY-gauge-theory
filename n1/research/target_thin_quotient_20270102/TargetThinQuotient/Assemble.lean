import TargetThinQuotient.Compare

/-! The sum over the cells is an ordered concatenation. The discarded remainder includes the possible lower fields in the lift. -/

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
theorem read_join (ρ : Word V → H) (L : List (Word V)) (D : List (SumOf V)) :
    read ρ L D.flatten = (D.map (read ρ L)).sum := by
  induction D with
  | nil => rfl
  | cons t D ih =>
    rw [List.flatten_cons,read_add,ih,List.map_cons,List.sum_cons]

theorem read_grid (ρ : Word V → H) (L : List (Word V)) {m : ℕ}
    (z : Fin m → SumOf V) :
    read ρ L (List.ofFn z).flatten = ∑ i, read ρ L (z i) := by
  rw [read_join,List.map_ofFn,List.sum_ofFn]
  rfl

theorem partition (r : realizes W θ ρ) {m : ℕ}
    (z : Fin m → SumOf V) {w : Word V}
    (e : discarded W θ L P ((1,w) :: scale (-1) (List.ofFn z).flatten)) :
    batch ρ L w - ∑ i, read ρ L (z i) ∈ columnSpan ρ L P := by
  have h := discarded_mem r e
  change (1 : ℂ) • batch ρ L w + read ρ L (scale (-1) (List.ofFn z).flatten) ∈ _ at h
  rwa [one_smul,read_scale,neg_one_smul,read_grid,←sub_eq_add_neg] at h

end
end TargetThinQuotient

#print axioms TargetThinQuotient.read_join
#print axioms TargetThinQuotient.read_grid
#print axioms TargetThinQuotient.partition
