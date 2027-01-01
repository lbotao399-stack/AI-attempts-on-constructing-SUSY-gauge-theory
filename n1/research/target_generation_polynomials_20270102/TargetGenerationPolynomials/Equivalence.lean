import TargetGenerationPolynomials.Classes

/-! The pure polynomial condition is equivalent to the limit estimate with actual target slots and also to the mixed cutoff estimate, whenever that array is supplied. -/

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
theorem polynomial_iff (h : IsBare X (family p N F) ι)
    (null : NullReference X ι c β reference)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop) (hφ : StrictMono φ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    checkRows p N c β (mixtures F) φ ψ (polynomials G) ↔
      original W' (thetaPlus o) (targets π ι G) := by
  have a := TargetGenerationWords.laws per lim
  have t := ref_null (ψ := ψ) a h null hp hφ hS hW onto hl
  rw [pure_iff h per lim hp hS hW st hl]
  exact (invisible_iff per lim a (classes a t G)).symm

theorem finite_iff {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
    (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
    (null : NullReference X ι c β reference)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop) (hφ : StrictMono φ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    checkRows p N c β (mixtures F) φ ψ (polynomials G) ↔
      cutoffEstimate Y c β φ ψ id (rows Y κ G) := by
  rw [polynomial_iff h null per lim hp hφ hS hW onto st hl,
    raw_estimate k h per lim hp hS hW st hl,targets_image]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.polynomial_iff
#print axioms TargetGenerationPolynomials.finite_iff
