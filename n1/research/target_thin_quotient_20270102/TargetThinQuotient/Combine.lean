import TargetThinQuotient.Batch

/-! Write a finite linear combination without extending the class of admissible words. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
def scale (c : ℂ) (E : SumOf V) : SumOf V :=
  E.map fun x => (c * x.1,x.2)

theorem read_add (ρ : Word V → H) (L : List (Word V)) (D E : SumOf V) :
    read ρ L (D ++ E) = read ρ L D + read ρ L E := by
  simp only [read,List.map_append,List.sum_append]

theorem read_scale (ρ : Word V → H) (L : List (Word V)) (E : SumOf V) (c : ℂ) :
    read ρ L (scale c E) = c • read ρ L E := by
  induction E with
  | nil => simp [scale,read]
  | cons t E ih =>
    change (c * t.1) • batch ρ L t.2 + read ρ L (scale c E) =
      c • (t.1 • batch ρ L t.2 + read ρ L E)
    rw [ih,mul_smul,smul_add]

def columnSpan (ρ : Word V → H) (L : List (Word V)) (P : Word V → Prop) :
    Submodule ℂ (Fin L.length → H) :=
  Submodule.span ℂ (batch ρ L '' {w | P w})

def uses (P : Word V → Prop) (E : SumOf V) : Prop := ∀ t ∈ E, P t.2

theorem read_mem (ρ : Word V → H) (L : List (Word V)) {P : Word V → Prop}
    {E : SumOf V} (b : uses P E) : read ρ L E ∈ columnSpan ρ L P := by
  induction E with
  | nil => exact Submodule.zero_mem _
  | cons t E ih =>
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ t.1 (Submodule.subset_span ⟨t.2,b t (List.mem_cons_self ..),rfl⟩)
    · exact ih (fun _ ht => b _ (List.mem_cons_of_mem _ ht))

end
end TargetThinQuotient

#print axioms TargetThinQuotient.scale
#print axioms TargetThinQuotient.read_add
#print axioms TargetThinQuotient.read_scale
#print axioms TargetThinQuotient.columnSpan
#print axioms TargetThinQuotient.uses
#print axioms TargetThinQuotient.read_mem
