import TargetGenerationPolynomials.Factor

/-! Put the actual target in the limit roster. In the finite polynomial test use its reference polynomial. Both rosters allow a further graded set of arbitrary bare insertions. -/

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
variable {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
def polynomials (G : ℕ → Set Bare) (i : ℕ) : Set Bare :=
  {x | ∃ l : TargetLabelMotion.Index, TargetGenerationSeeds.order l = i ∧
    reference (TargetReconstruction.unit l.val) = x} ∪ G i

def targets (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (G : ℕ → Set Bare)
    (i : ℕ) : Set V :=
  {v | ∃ l : TargetLabelMotion.Index, TargetGenerationSeeds.order l = i ∧ center π l = v} ∪
    baseLabel π ι '' G i

theorem targets_image (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
    (π : X.R →ₗ[ℂ] V) (G : ℕ → Set Bare) :
    image (send k h π) (rows Y κ G) = targets π ι G := by
  funext i
  ext x
  simp only [image,rows,targets,Set.mem_image,Set.mem_union,Set.mem_setOf_eq]
  constructor
  · rintro ⟨_,(⟨l,t,rfl⟩|⟨v,b,rfl⟩),rfl⟩
    · exact Or.inl ⟨l,t,(send_center k h π _).symm⟩
    · exact Or.inr ⟨v,b,(send_bare k h π _).symm⟩
  · rintro (⟨l,t,rfl⟩|⟨v,b,rfl⟩)
    · exact ⟨_,Or.inl ⟨l,t,rfl⟩,send_center k h π _⟩
    · exact ⟨_,Or.inr ⟨v,b,rfl⟩,send_bare k h π _⟩

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.polynomials
#print axioms TargetGenerationPolynomials.targets
#print axioms TargetGenerationPolynomials.targets_image
