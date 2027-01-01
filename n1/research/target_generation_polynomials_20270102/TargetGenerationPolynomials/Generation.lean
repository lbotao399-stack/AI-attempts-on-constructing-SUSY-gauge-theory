import TargetGenerationPolynomials.LowRows

/-! Supply the generation estimate on the selected array from the pure polynomial measurements, without introducing a second raw array. -/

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
theorem generate (h : IsBare X (family p N F) ι)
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
    (fit : fits F φ ψ G)
    (est : checkRows p N c β (mixtures F) φ ψ (polynomials G)) :
    Approximated W' (first π ι G) := by
  obtain ⟨C,per,lim⟩ := projected hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star
    label faithful hl
  obtain ⟨s,hs⟩ := choose_pair h onto
  have move := move_lift h null (familyDiff p N F) hc hp hN hp' hφ hψ hS hW hl hs
  have e := (polynomial_iff h null (ψ := ψ) per lim (hp'.comp hψ.tendsto_atTop)
    hφ hS hW onto star hl).mp est
  have a := TargetGenerationWords.laws per lim
  refine schedule per lim move ?_ (target_base π ι G) e
  apply (reduced a h null hc hp hN hp' hφ hψ hS hW hl onto hs).mpr
  refine ⟨fun l => listed a _ (includes_center π ι G l),fun l => ?_⟩
  obtain ⟨q,x,b,mem,eq⟩ := fit l
  have t := ref_null (ψ := ψ) a h null (hp'.comp hψ.tendsto_atTop) hφ hS hW onto hl
  exact fit_in_span h a hc (hp'.comp hψ.tendsto_atTop) hS hW onto hl
    (isCompact_closedBall _ b) eq fun z => offered_row a t (mem z)

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.generate
