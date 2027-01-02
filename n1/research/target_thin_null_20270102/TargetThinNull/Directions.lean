import TargetThinNull.First

/-! The one-sided test from the end of the proof of Schedule field equations, Theorem 1. The norm on the full label space can be arbitrary. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}

def directions (H : Submodule ℂ E) (Y : ℕ → Submodule ℂ E) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℕ → E, (∀ i, x i ∈ Y (φ i) ∧ ‖x i‖ = 1) →
    ∀ a, Tendsto x atTop (𝓝 a) → a ∈ H

theorem uniform_unit [FiniteDimensional ℂ E] (test : directions H Y)
    {F : E →ₗ[ℂ] E} (kill : ∀ a ∈ H, F a = 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ q in atTop, ∀ x ∈ Y q, ‖x‖ = 1 → ‖F x‖ ≤ ε := by
  by_contra h
  have bad : ∃ᶠ q in atTop, ∃ x ∈ Y q, ‖x‖ = 1 ∧ ε < ‖F x‖ := by
    simpa [Filter.Frequently] using h
  obtain ⟨φ,hφ,u⟩ := extraction_of_frequently_atTop bad
  choose x h₁ h₂ h₃ using u
  have m : ∀ i, x i ∈ Metric.sphere (0 : E) 1 :=
    fun i => by simpa [Metric.mem_sphere] using h₂ i
  obtain ⟨a,_,ψ,hψ,e⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq m
  have ha := test _ (hφ.comp hψ) _ (fun i => ⟨h₁ (ψ i),h₂ (ψ i)⟩) _ e
  have k := (F.continuous_of_finiteDimensional.continuousAt.tendsto.comp e).norm
  have ne := le_of_tendsto_of_tendsto tendsto_const_nhds k
    (Eventually.of_forall fun i => (h₃ (ψ i)).le)
  rw [kill a ha,norm_zero] at ne
  exact pos.not_ge ne

end
end TargetThinNull

#print axioms TargetThinNull.directions
#print axioms TargetThinNull.uniform_unit
