import TargetThinQuotient.Residual

/-! The quotient norm is the greatest lower bound of the errors in (24), even for an empty list. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
theorem exact_inf (ρ : Word V → H) (L : List (Word V)) (P : Word V → Prop)
    (x : Fin L.length → H) :
    IsGLB {r : ℝ | ∃ E : SumOf V, uses P E ∧ ‖x - read ρ L E‖ = r}
      ‖project ρ L P x‖ := by
  constructor
  · rintro _ ⟨E,e,rfl⟩
    exact sub_le _ e
  · intro b h
    apply le_of_forall_pos_le_add
    intro ε p
    obtain ⟨E,e,g⟩ := close (ρ := ρ) (P := P) x p
    exact (h ⟨E,e,rfl⟩).trans g.le

theorem vanishes {P : Word V → Prop} {w : Word V} (b : P w) :
    project ρ L P (batch ρ L w) = 0 := by
  rw [project,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨w,b,rfl⟩

theorem contract (ρ : Word V → H) (L : List (Word V)) (P : Word V → Prop)
    (x : Fin L.length → H) : ‖project ρ L P x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

end
end TargetThinQuotient

#print axioms TargetThinQuotient.exact_inf
#print axioms TargetThinQuotient.vanishes
#print axioms TargetThinQuotient.contract
