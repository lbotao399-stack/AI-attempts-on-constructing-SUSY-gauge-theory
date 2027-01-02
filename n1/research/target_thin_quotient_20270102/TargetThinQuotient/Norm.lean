import TargetThinQuotient.Realize

/-! Identify the norm of a formal combination with its full ordered Gram expression. No quotient by individual summands is taken. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
def vector (ρ : Word V → H) (z : SumOf V) : H :=
  (z.map fun t => t.1 • ρ t.2).sum

theorem vector_eq (ρ : Word V → H) (z : SumOf V) :
    vector ρ z = ∑ i, (z.get i).1 • ρ (z.get i).2 := by
  unfold vector
  conv => lhs; rw [← List.ofFn_get z,List.map_ofFn,List.sum_ofFn]
  rfl

theorem pairing (r : realizes W θ ρ) {z : SumOf V} (f : ∀ t ∈ z, future t.2) :
    ⟪vector ρ z,vector ρ z⟫_ℂ =
      TargetGenerationWords.form W θ (fun i => (z.get i).2) (fun i => (z.get i).1) := by
  rw [vector_eq,sum_inner,TargetGenerationWords.form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left,inner_smul_right,r _ _ (f _ (z.get_mem i)) (f _ (z.get_mem j))]
  exact (mul_assoc ..).symm

theorem measured (r : realizes W θ ρ) {z : SumOf V} (f : ∀ t ∈ z, future t.2) :
    osNorm W θ z = ‖vector ρ z‖ := by
  rw [osNorm,←pairing r f,show (⟪vector ρ z,vector ρ z⟫_ℂ).re = ‖vector ρ z‖^2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _,Real.sqrt_sq (norm_nonneg _)]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.vector
#print axioms TargetThinQuotient.vector_eq
#print axioms TargetThinQuotient.pairing
#print axioms TargetThinQuotient.measured
