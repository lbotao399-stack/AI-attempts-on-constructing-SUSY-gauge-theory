import TargetThinRank.Pair

/-! The dimension and the direction statements use only separated products at short distances. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {J J₀ : Type} [Fintype J₀] {b : Module.Basis J₀ ℂ E}
    {ρ : ℕ → E ≃ₗ[ℂ] E} {D : ℕ → J → Block I} {F₀ : J → E →L[ℂ] ℂ}

variable [FiniteDimensional ℂ E] {T : I → Experiment X.R E}

theorem field_upper (h : short W₀ T ρ D b F₀) :
    Module.finrank ℂ (nullSpace W₀ T) ≤ Module.finrank ℂ (common F₀) :=
  short_rank (limits_uv h) (zero_uv D)

theorem quotient (h : short W₀ T ρ D b F₀) :
    Module.finrank ℂ (E ⧸ common F₀) ≤ Module.finrank ℂ (E ⧸ nullSpace W₀ T) := by
  have a := (common F₀).finrank_quotient_add_finrank
  have u := (nullSpace W₀ T).finrank_quotient_add_finrank
  have g := field_upper h
  omega

theorem field_directions (h : short W₀ T ρ D b F₀) :
    directions (common F₀) (transported ρ (nullSpace W₀ T)) :=
  short_directions (limits_uv h) (zero_uv D)

end
end TargetThinRank

#print axioms TargetThinRank.field_upper
#print axioms TargetThinRank.quotient
#print axioms TargetThinRank.field_directions
