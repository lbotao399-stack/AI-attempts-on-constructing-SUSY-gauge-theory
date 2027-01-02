import TargetThinQuotient.WordData

/-! The resulting one-list bound passes to the selected finite probes with the actual mixture. No projection of the lower subspace onto the twenty-six centers is assumed. -/

namespace TargetThinQuotient
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetGenerationSeeds
open TargetBareDifferences (moves Seeds code family family_path D action familyDiff move_lift choose_pair Readings)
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
open TargetGenerationPolynomials (polynomials targets checkRows sumTest probe)
variable {x R : ℕ → ℝ}
theorem to_measurements (h : IsBare X (family p N F) ι)
    (null : NullReference X ι c β reference)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop) (hφ : StrictMono φ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w)
    (g : growth x R) (z : input W' (thetaPlus o) (targets π ι G) x R) :
    sumTest (probe p N c β (mixtures F) φ ψ) (polynomials G) := by
  apply (TargetGenerationPolynomials.one_iff h null per lim hp hφ hS hW onto st hl).mpr
  exact original_estimate (oriented per lim) g z

theorem to_approximation
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (move : moves W' D') (cov : covered W' D' A)
    (base : ∀ i < 10, A i ⊆ M)
    (g : growth x R) (z : input W' (thetaPlus o) A x R) :
    Approximated W' M :=
  schedule per lim move cov base (original_estimate (oriented per lim) g z)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.to_measurements
#print axioms TargetThinQuotient.to_approximation
