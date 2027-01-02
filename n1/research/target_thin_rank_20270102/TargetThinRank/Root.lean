import TargetThinRank.Bridge
import TargetThinRank.Companion
import TargetThinNull.Root

/-! Use triangular lattice data and classical readings in the original generation conclusion. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
open TargetProductBridge
open TargetGenerationWords TargetGenerationSeeds
open TargetBareDifferences (Seeds family)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference)
open TargetLabelMotion (Index reduce remainder)

open TargetBareTransport (words)
open TargetBareClover (mixtures)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {G : ℕ → Set Bare} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
open TargetGenerationPolynomials (sumTest targets probe polynomials)
theorem from_lattice (h : IsBare X (family p N F) ι)
    (null : NullReference X ι c β reference)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (laws : X.Laws S)
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (onto : Function.Surjective π)
    (ker : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (star : ∀ r, π (X.θ • r) = o.star (π r))
    (label : ∀ u, π (X.b u) = timed j u)
    (faithful : ∀ u, timed j u = 0 → X.b u = 0)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (fit : TargetGenerationSeeds.fits F φ ψ G)
    (e : ∀ i < 10, FiniteDimensional ℂ (Submodule.span ℂ (G i)))
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (σ : V → X.R) (r : ∀ v, π (σ v) = v)
    (z : rawSparse X c β φ ψ π σ S o T W' W (targets π ι G)) :
    sumTest (probe p N c β (mixtures F) φ ψ) (polynomials G) ∧
    FiniteDimensional ℂ (first π ι G) ∧
    Module.finrank ℂ (first π ι G) ≤ 26 + Module.finrank ℂ (lowSpan G) ∧
    Approximated W' (first π ι G) := by
  have g : Tendsto (fun m => p (ψ m)) atTop atTop := hp'.comp hψ.tendsto_atTop
  exact TargetThinNull.from_lattice h null hc hp hN hp' cells hφ hψ hS hW laws
    o j onto ker rot star label faithful hl fit e per lim σ r
    (sparse_of_raw hc hS hW g hp hN hφ z)

end
end TargetThinRank

#print axioms TargetThinRank.from_lattice
