import TargetGenerationPolynomials.Families

/-! The separated insertion identity is used only on the twenty-six reference rows. No linear inverse on the test quotient is needed. -/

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
theorem classes (a : Words.SmearedLaws W')
    (t : ∀ u, π (X.b u) - baseLabel π ι (reference u) ∈ invisible a)
    (G : ℕ → Set Bare) :
    image (invisible a).mkQ (targets π ι G) =
      image (invisible a).mkQ (image (baseLabel π ι) (polynomials G)) := by
  let P := (invisible a).mkQ
  have e : ∀ l : TargetLabelMotion.Index, P (center π l) =
      P (baseLabel π ι (reference (TargetReconstruction.unit l.val))) := by
    intro l
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker]
    rw [show LinearMap.ker P = invisible a from Submodule.ker_mkQ _]
    exact t _
  funext i
  ext x
  simp only [image,targets,polynomials,Set.mem_image,Set.mem_union,Set.mem_setOf_eq]
  constructor
  · rintro ⟨_,(⟨l,p,rfl⟩|⟨v,b,rfl⟩),rfl⟩
    · exact ⟨_,⟨_,Or.inl ⟨l,p,rfl⟩,rfl⟩,(e l).symm⟩
    · exact ⟨_,⟨v,Or.inr b,rfl⟩,rfl⟩
  · rintro ⟨_,⟨_,(⟨l,p,rfl⟩|b),rfl⟩,rfl⟩
    · exact ⟨_,Or.inl ⟨l,p,rfl⟩,e l⟩
    · exact ⟨_,Or.inr ⟨_,b,rfl⟩,rfl⟩

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.classes
