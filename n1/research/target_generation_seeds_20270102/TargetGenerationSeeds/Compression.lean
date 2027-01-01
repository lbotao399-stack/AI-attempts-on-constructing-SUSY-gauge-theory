import TargetGenerationSeeds.Offered

/-! Generation for a chosen list of physical columns, allowing the bounded expansion of each supplementary monomial to change with the cutoff and the period. -/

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
theorem generate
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
    (base : ∀ i < 10, image (send k h π) (rows Y κ G) i ⊆ M)
    (est : cutoffEstimate Y c β φ ψ id (rows Y κ G)) :
    Approximated W' M := by
  obtain ⟨C,per,lim⟩ := projected hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star
    label faithful hl
  obtain ⟨s,hs⟩ := choose_pair h onto
  have move := move_lift h null (familyDiff p N F) hc hp hN hp' hφ hψ hS hW hl hs
  have e := (raw_estimate k h (ψ := ψ) per lim (hp'.comp hψ.tendsto_atTop)
    hS hW star hl).mp est
  have a := TargetGenerationWords.laws per lim
  refine schedule per lim move ?_ base e
  apply (reduced a h null hc hp hN hp' hφ hψ hS hW hl onto hs).mpr
  refine ⟨fun l => listed a _ (in_center k h π G l),fun l => ?_⟩
  obtain ⟨q,x,b,mem,eq⟩ := fit l
  have t := ref_null (ψ := ψ) a h null (hp'.comp hψ.tendsto_atTop) hφ hS hW onto hl
  exact fit_in_span h a hc (hp'.comp hψ.tendsto_atTop) hS hW onto hl
    (isCompact_closedBall _ b) eq fun z => available k h a t (mem z)

include k h in
theorem generate_first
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
    (est : cutoffEstimate Y c β φ ψ id (rows Y κ G)) :
    Approximated W' (first π ι G) := by
  rw [← first_rows k h, map_lower]
  refine generate k h null hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star
    label faithful hl fit ?_ est
  intro i hi x hx
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.generate
#print axioms TargetGenerationSeeds.generate_first
