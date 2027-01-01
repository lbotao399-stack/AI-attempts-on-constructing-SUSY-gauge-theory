import TargetGenerationPolynomials.Positive

/-! All simultaneous errors can be tested by summing the real parts of their full quadratic forms at one common pair of grid indices. -/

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
theorem trace_iff (h : IsBare X (family p N F) ι)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    checkRows p N c β (mixtures F) φ ψ G ↔
      sumTest (probe p N c β (mixtures F) φ ψ) G := by
  apply one_sum
  intro z a
  have w : probe p N c β (mixtures F) φ ψ z =
      finiteGram X c β φ ψ id (push ι (push (code []) z)) := by
    rw [← probe_eq h]
    funext m n
    exact congrArg Complex.re (code_matrix p N F c β z (ψ m) (φ n))
  rw [w]
  apply finite_limit per lim hp hS hW st hl
  simpa only [push,List.forall_mem_map,same_future] using a

theorem one_iff (h : IsBare X (family p N F) ι)
    (null : NullReference X ι c β reference)
    (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop) (hφ : StrictMono φ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    sumTest (probe p N c β (mixtures F) φ ψ) (polynomials G) ↔
      original W' (thetaPlus o) (targets π ι G) := by
  rw [←trace_iff h per lim hp hS hW st hl,
    polynomial_iff h null per lim hp hφ hS hW onto st hl]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.trace_iff
#print axioms TargetGenerationPolynomials.one_iff
