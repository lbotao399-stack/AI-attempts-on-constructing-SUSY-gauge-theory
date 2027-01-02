import TargetThinQuotient.Lift

/-! Use the seminormed quotient by the common span, with no assumption of closedness or attainment. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
abbrev SpaceOf (ρ : Word V → H) (L : List (Word V)) (P : Word V → Prop) :=
  (Fin L.length → H) ⧸ columnSpan ρ L P

def project (ρ : Word V → H) (L : List (Word V)) (P : Word V → Prop) :
    (Fin L.length → H) →ₗ[ℂ] SpaceOf ρ L P := (columnSpan ρ L P).mkQ

variable {P : Word V → Prop}

theorem sub_le (x : Fin L.length → H) {E : SumOf V} (e : uses P E) :
    ‖project ρ L P x‖ ≤ ‖x - read ρ L E‖ := by
  have k : project ρ L P (read ρ L E) = 0 := by
    rw [project,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact read_mem _ _ e
  have h := Submodule.Quotient.norm_mk_le (columnSpan ρ L P) (x - read ρ L E)
  change ‖project ρ L P (x - read ρ L E)‖ ≤ _ at h
  rwa [map_sub,k,sub_zero] at h

theorem close (x : Fin L.length → H) {ε : ℝ} (p : 0 < ε) :
    ∃ E : SumOf V, uses P E ∧ ‖x - read ρ L E‖ < ‖project ρ L P x‖ + ε := by
  obtain ⟨m,h,b⟩ := Submodule.Quotient.norm_mk_lt (project ρ L P x) p
  have d : x - m ∈ columnSpan ρ L P := (Submodule.Quotient.eq _).mp h.symm
  obtain ⟨E,e,r⟩ := lift d
  exact ⟨E,e,by rwa [r,sub_sub_cancel]⟩

end
end TargetThinQuotient

#print axioms TargetThinQuotient.SpaceOf
#print axioms TargetThinQuotient.project
#print axioms TargetThinQuotient.sub_le
#print axioms TargetThinQuotient.close
