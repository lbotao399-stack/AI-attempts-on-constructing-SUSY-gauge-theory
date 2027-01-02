import TargetThinQuotient.Exterior

/-! Equality of the scalar readings on all forward bras implies equality of the simultaneous vectors. Only the two finite combinations need testing in the proof. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable {D E : SumOf V} {s w : Word V} {κ : ℝ}
def equal (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (D E : SumOf V) : Prop :=
  legal L D ∧ legal L E ∧
    ∀ w ∈ L, ∀ s, future s → scalar W θ D w s = scalar W θ E w s

theorem left_zero (d : legal L D) (i : Fin L.length) {z : H}
    (e : ∀ s, future s → ⟪ρ s,z⟫_ℂ = 0) : ⟪read ρ L D i,z⟫_ℂ = 0 := by
  rw [read_apply]
  induction D with
  | nil => simp
  | cons t D ih =>
    rw [List.map_cons,List.sum_cons,inner_add_left,inner_smul_left,
      e _ (d _ (L.get_mem i) _ (List.mem_cons_self ..)),
      ih (fun w hw _ ht => d _ hw _ (List.mem_cons_of_mem t ht)),mul_zero,add_zero]

theorem read_eq (r : realizes W θ ρ) (e : equal W θ L D E) :
    read ρ L D = read ρ L E := by
  funext i
  have b : ∀ s, future s → ⟪ρ s,read ρ L D i - read ρ L E i⟫_ℂ = 0 := by
    intro s p
    rw [inner_sub_right,inner_read r e.1 i p,inner_read r e.2.1 i p]
    exact sub_eq_zero.mpr (e.2.2 _ (L.get_mem i) s p)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,left_zero e.1 i b,left_zero e.2.1 i b,sub_zero]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.equal
#print axioms TargetThinQuotient.left_zero
#print axioms TargetThinQuotient.read_eq
