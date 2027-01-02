import TargetThinRank.Fit
import TargetThinRank.Components

/-! The ultraviolet coordinate changes need no bounds, even along the selected subsequence. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable [FiniteDimensional ℂ E] {ρ : ℕ → E ≃ₗ[ℂ] E}
    {A : ℕ → I → E →L[ℂ] ℂ}

def transported (ρ : ℕ → E ≃ₗ[ℂ] E) (H : Submodule ℂ E) (q : ℕ) : Submodule ℂ E :=
  H.map (ρ q).toLinearMap

omit [FiniteDimensional ℂ E] in
theorem same_rank (ρ : ℕ → E ≃ₗ[ℂ] E) (H : Submodule ℂ E) (q : ℕ) :
    Module.finrank ℂ (transported ρ H q) = Module.finrank ℂ H :=
  (ρ q).finrank_map_eq H

theorem short_rank (t : ∀ i, Tendsto (fun q => A q i) atTop (𝓝 (F i)))
    (z : ∀ q, transported ρ H q ≤ common (A q)) :
    Module.finrank ℂ H ≤ Module.finrank ℂ (common F) := by
  obtain ⟨s,δ,h,u⟩ := certificate t
  obtain ⟨q,b⟩ := u.exists
  rw [← same_rank ρ H q]
  apply b
  intro x hx i _
  rw [mem_common.mp (z q hx) i,norm_zero]
  positivity

omit [FiniteDimensional ℂ E] in
theorem short_directions (t : ∀ i, Tendsto (fun q => A q i) atTop (𝓝 (F i)))
    (z : ∀ q, transported ρ H q ≤ common (A q)) :
    directions (common F) (transported ρ H) := by
  intro φ mono x hx a ha
  apply mem_common.mpr
  intro i
  have eu : Continuous (fun p : (E →L[ℂ] ℂ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have b := (eu.tendsto _).comp (((t i).comp mono.tendsto_atTop).prodMk_nhds ha)
  exact tendsto_nhds_unique b (tendsto_const_nhds.congr'
    (Eventually.of_forall fun j => (mem_common.mp (z _ (hx j).1) i).symm))

end
end TargetThinRank

#print axioms TargetThinRank.transported
#print axioms TargetThinRank.same_rank
#print axioms TargetThinRank.short_rank
#print axioms TargetThinRank.short_directions
