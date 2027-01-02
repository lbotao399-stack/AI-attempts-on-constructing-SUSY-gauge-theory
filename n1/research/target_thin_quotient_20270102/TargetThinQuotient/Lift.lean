import TargetThinQuotient.Combine

/-! Every vector in the simultaneous lower span is represented by one finite list with common coefficients for all spectators. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
theorem lift {P : Word V → Prop} {y : Fin L.length → H} (h : y ∈ columnSpan ρ L P) :
    ∃ E : SumOf V, uses P E ∧ read ρ L E = y := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact ⟨[(1,w)],by simpa only [uses,List.forall_mem_singleton,Set.mem_setOf_eq] using hw,by simp [read]⟩
  | zero => exact ⟨[],by simp [uses],rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨D,d,rfl⟩ := hy
    obtain ⟨E,e,rfl⟩ := hz
    exact ⟨D ++ E,by simpa only [uses,List.forall_mem_append] using And.intro d e,read_add ..⟩
  | smul c y _ hy =>
    obtain ⟨D,d,rfl⟩ := hy
    exact ⟨scale c D,by simpa only [uses,scale,List.forall_mem_map] using d,read_scale ..⟩

theorem mem_iff {P : Word V → Prop} {y : Fin L.length → H} :
    y ∈ columnSpan ρ L P ↔ ∃ E : SumOf V, uses P E ∧ read ρ L E = y := by
  refine ⟨lift,?_⟩
  rintro ⟨E,e,rfl⟩
  exact read_mem _ _ e

end
end TargetThinQuotient

#print axioms TargetThinQuotient.lift
#print axioms TargetThinQuotient.mem_iff
