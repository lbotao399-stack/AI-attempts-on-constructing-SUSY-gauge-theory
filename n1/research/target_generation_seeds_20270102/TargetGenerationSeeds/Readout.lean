import TargetGenerationSeeds.LowRank

/-! Supply the two fields finite and approximated in the original Readings record. This also gives LimitData for precisely the same projected law. The other physics inputs are kept explicit. -/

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
open scoped ComplexConjugate
include k h in
theorem selected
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
    (o' : Ops (Field → ℂ)) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ)
    (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (momentum : MomentumOn W' (first π ι G))
    (mixed : mixedTest W' (first π ι G) δ (fun α => o.adjointVariation (δ α)))
    (zero : ∀ α β (a b : Word V) (v : V) (t : Test), LabelsIn (first π ι G) (a ++ (v,t) :: b) →
      Disjoined (a ++ (v,t) :: b) →
      W' (a ++ (δ α (δ β v) + δ β (δ α v),t) :: b) = 0)
    (skew : skewTest W' (first π ι G) (variationTensor o j δ z y) R)
    (spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
      Tendsto (fun r => fluxOut (fun μ p =>
        ((p - x i) ρ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
        ((p - x i) σ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
        (x i) r) (𝓝[>] 0)
        (𝓝 (pointsOf W' (k+1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
          n ρ σ (u i) * pointsOf W' k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j))))
    (mean : ∀ ρ σ v x, pointsOf W' 1 x (fun _ => turnGenerator o ρ σ v) = 0)
    (conserved : currentTest W' (first π ι G) j z y)
    (w_ne : w ≠ 0)
    (upper : ∀ α, NullOn W' (first π ι G) (δ α (j (TargetReconstruction.unit (.bilinear true))) - w • j (varied α)))
    (lower : ∀ α, NullOn W' (first π ι G) (δ α (j (TargetReconstruction.unit (.bilinear false)))))
    (labels : TargetLabels o o' j)
    (flux : UpperFluxLaws o (pointsOf W') j δ z y)
    (interaction : ShortDistance o (pointsOf W') j) :
    Nonempty (Readings X W) ∧ Nonempty (LimitData X W) := by
  have finite := (first_rank π ι (finite_low e)).1
  have appr := generate_first k h null hc hp hN hp' cells hφ hψ hS hW laws o j
    onto ker rot star label faithful hl fit est
  have inputs : Nonempty (Readings X W) :=
    ⟨⟨V,o,o',j,δ,z,y,w,R,n,π,onto,ker,rot,star,label,faithful,W',hl,first π ι G,
      finite,appr,momentum,mixed,zero,skew,spin,mean,conserved,w_ne,upper,lower,
      labels,flux,interaction⟩⟩
  exact ⟨inputs,(same_limit h null (familyDiff p N F) hc hp hN hp' cells hφ hψ hS hW laws).mpr
    inputs⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.selected
