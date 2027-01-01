import TargetGenerationSeeds.Readout

/-! With the lower momentum input, derive the full word laws and promote the null tests on precisely the low span constructed here. Selected reads for the remaining inputs are in Readout. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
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
variable {K : Submodule ℂ V} {a : Words.SmearedLaws W'}
open TargetBareClover (orbit complete mixtures allowed)
variable {J : Set (List Letter)}
open TargetBareTransport (words)
open TargetBareSeeds (embedSeed embed_bare embed_target embedded_adjoint seed_limit pull)
variable {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
  {B : ℕ → Set Y.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {C0 : Set (I → ℂ)} {U : Set Bare}
variable {G : ℕ → Set Bare}
include k h in
theorem consequences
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
    (e : ∀ i < 10, FiniteDimensional ℂ (Submodule.span ℂ (G i)))
    (est : cutoffEstimate Y c β φ ψ id (rows Y κ G))
    (mom : MomentumOn W' (first π ι G)) :
    FiniteDimensional ℂ (first π ι G) ∧
    Module.finrank ℂ (first π ι G) ≤ 26 + Module.finrank ℂ (lowSpan G) ∧
    Approximated W' (first π ι G) ∧
    ∃ C, PeriodicLaws o (fun m => p (ψ m)) C ∧ WordLaws W' C ∧
      ∀ v, NullOn W' (first π ι G) v → NullOn W' ⊤ v ∧ IsNull (pointsOf W') v := by
  obtain ⟨finite,r⟩ := first_rank π ι (finite_low e)
  have g := generate_first k h null hc hp hN hp' cells hφ hψ hS hW laws o j
    onto ker rot star label faithful hl fit est
  obtain ⟨C,per,lim⟩ := projected hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star
    label faithful hl
  exact ⟨finite,r,g,C,per,after_generation per lim g mom⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.consequences
