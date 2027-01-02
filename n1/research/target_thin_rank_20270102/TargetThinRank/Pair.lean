import TargetThinRank.Block

/-! Keep the full and detached readings separate until after the literal finite linear combination. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable [FiniteDimensional ℂ E] {R J : Type} {W : Word R → ℂ}
    {T : I → Experiment R E} {ρ : ℕ → E ≃ₗ[ℂ] E}

def full (W : Word R → ℂ) (T : I → Experiment R E)
    (D : Block I) (x : E) : ℂ :=
  ∑ j, let t := T (D.tag j)
       D.weight j * applySum W (extend (row t x) t.spectator)

def disconnected (W : Word R → ℂ) (T : I → Experiment R E)
    (D : Block I) (x : E) : ℂ :=
  ∑ j, let t := T (D.tag j)
       D.weight j * (applySum W (row t x) * W t.spectator)

theorem difference (D : Block I) (U : E ≃ₗ[ℂ] E) (x : E) :
    reading W T D U x = full W T D (U.symm x) - disconnected W T D (U.symm x) := by
  simp only [reading_apply,full,disconnected,connected,mul_sub,Finset.sum_sub_distrib]

variable {D : ℕ → J → Block I} {J₀ : Type} [Fintype J₀]
    {b : Module.Basis J₀ ℂ E} {F₀ : J → E →L[ℂ] ℂ}

def short (W : Word R → ℂ) (T : I → Experiment R E)
    (ρ : ℕ → E ≃ₗ[ℂ] E) (D : ℕ → J → Block I)
    (b : Module.Basis J₀ ℂ E) (F₀ : J → E →L[ℂ] ℂ) : Prop :=
  ∀ i j, Tendsto (fun q => full W T (D q i) ((ρ q).symm (b j)))
      atTop (𝓝 (F₀ i (b j))) ∧
    Tendsto (fun q => disconnected W T (D q i) ((ρ q).symm (b j))) atTop (𝓝 0)

theorem limits_uv (h : short W T ρ D b F₀) (i : J) :
    Tendsto (fun q => ultraviolet W T ρ D q i) atTop (𝓝 (F₀ i)) := by
  apply component_limit (b := b)
  intro j
  simpa only [ultraviolet,difference,sub_zero] using (h i j).1.sub (h i j).2

end
end TargetThinRank

#print axioms TargetThinRank.full
#print axioms TargetThinRank.disconnected
#print axioms TargetThinRank.difference
#print axioms TargetThinRank.short
#print axioms TargetThinRank.limits_uv
