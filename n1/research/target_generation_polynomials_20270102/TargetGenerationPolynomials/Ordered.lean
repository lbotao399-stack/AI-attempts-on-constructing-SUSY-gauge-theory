import TargetGenerationPolynomials.Transfer

/-! Identify the bare scalar test with the estimate on precisely the imaged subfamily. This proof neither assumes a sign for finite matrices nor divides by a separate comparison vacuum. -/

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
def checkRows (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ) (G : ℕ → Set Bare) : Prop :=
  test (probe p N c β mix φ ψ) G

theorem raw_iff (h : IsBare X mix ι) (φ ψ : ℕ → ℕ) :
    checkRows p N c β mix φ ψ G ↔
      cutoffEstimate X c β φ ψ id (image ι G) :=
  transport ι (probe_eq h c β φ ψ)

theorem coded_iff (F : Seeds) (φ ψ : ℕ → ℕ) :
    checkRows p N c β (mixtures F) φ ψ G ↔
      checkRows p N c β (family p N F) φ ψ (image (code []) G) :=
  transport (code []) fun z => funext₂ fun m n =>
    congrArg Complex.re (code_matrix p N F c β z (ψ m) (φ n))

theorem pure_iff (h : IsBare X (family p N F) ι)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    checkRows p N c β (mixtures F) φ ψ G ↔
      original W' (thetaPlus o) (image (baseLabel π ι) G) := by
  rw [coded_iff,raw_iff h,before_quotient per lim hp hS hW st hl]
  have eq : image π (image ι (image (code []) G)) = image (baseLabel π ι) G := by
    funext i
    rw [image,image,image,image,Set.image_image,Set.image_image]
    rfl
  rw [eq]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.checkRows
#print axioms TargetGenerationPolynomials.raw_iff
#print axioms TargetGenerationPolynomials.coded_iff
#print axioms TargetGenerationPolynomials.pure_iff
