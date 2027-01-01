import TargetGenerationPolynomials.Equivalence

/-! The low subspace retains the physical target labels. Only the input list of the numerical test has been changed. -/

namespace TargetGenerationPolynomials
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetGenerationSeeds
open TargetBareDifferences (Seeds code family family_path D action familyDiff move_lift choose_pair Readings)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)

open TargetBareTransport (words)
open TargetBareClover (mixtures)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {G : ℕ → Set Bare} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
theorem includes_center (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (G : ℕ → Set Bare)
    (l : TargetLabelMotion.Index) :
    center π l ∈ targets π ι G (TargetGenerationSeeds.order l) :=
  Or.inl ⟨l,rfl,rfl⟩

theorem target_base (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (G : ℕ → Set Bare) :
    ∀ i < 10, targets π ι G i ⊆ first π ι G := by
  rintro i hi _ (⟨l,_,rfl⟩|⟨x,hx,rfl⟩)
  · exact Submodule.subset_span (Or.inl ⟨l,rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨x,Set.mem_iUnion.mpr
      ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩,rfl⟩)

theorem offered_row (a : Words.SmearedLaws W')
    (t : ∀ u, π (X.b u) - baseLabel π ι (reference u) ∈ invisible a)
    {v : Bare} (b : v ∈ offered G) :
    baseLabel π ι v ∈ reach a D' (targets π ι G) := by
  rcases b with ⟨l,rfl⟩|b
  · apply exchange a _ (listed a D' (includes_center π ι G l))
    rw [← neg_sub]
    exact (invisible a).neg_mem (t _)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp b
    exact listed a D' (show baseLabel π ι v ∈ targets π ι G i from Or.inr ⟨v,hi,rfl⟩)

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.includes_center
#print axioms TargetGenerationPolynomials.target_base
#print axioms TargetGenerationPolynomials.offered_row
