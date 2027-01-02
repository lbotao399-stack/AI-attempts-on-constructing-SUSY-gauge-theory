import TargetThinVolume.Spectator

/-! The weighted sum of the component bounds controls the corrected polynomial. There is no division by the coefficient of a possibly vanishing subword. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
open TargetThinQuotient
variable {κ : ℝ} {P : Word V → Prop} {L : List (Word V)}
variable {θ : Word V → Word V} {E : SumOf V}
omit [AddCommGroup V] [Module ℂ V]
theorem corrected (p : OS W' θ) {l : ℕ} {a : Fin l → ℂ} {z : Fin l → SumOf V}
    (e : equal W' θ [[]] E (combination a z)) {b : Fin l → ℝ}
    (h : ∀ i, osNorm W' θ (z i) ≤ b i) :
    osNorm W' θ E ≤ ∑ i, ‖a i‖ * b i := by
  obtain ⟨H,g,t,k,ρ,r⟩ := existence p
  rw [← unit_read r e.1,read_eq r e,combination,read_grid]
  exact norm_sum_le_of_le _ fun i _ => by
    rw [read_scale,norm_smul,unit_read r (members e.2.1 i)]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem permitted (h : legal [[]] E) : ∀ t ∈ E, future t.2 := by
  intro t ht
  simpa using h [] (List.mem_singleton_self _) t ht

end
end TargetThinVolume

#print axioms TargetThinVolume.corrected
#print axioms TargetThinVolume.permitted
