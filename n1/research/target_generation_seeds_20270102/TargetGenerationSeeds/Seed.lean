import TargetGenerationSeeds.Equivalence

/-! Read the Estimate of Schedule generation on the fitted array Y itself. Neither derivative labels nor a projection enter the input matrix. -/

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
def send (π : X.R →ₗ[ℂ] V) : Y.R →ₗ[ℂ] V := π.comp (embedSeed k h)

theorem send_center (π : X.R →ₗ[ℂ] V) (x : Field → ℂ) :
    send k h π (Y.b x) = π (X.b x) := by
  rw [send, LinearMap.comp_apply,embed_target]

theorem send_bare (π : X.R →ₗ[ℂ] V) (x : Bare) :
    send k h π (κ x) = baseLabel π ι x := by
  rw [send, LinearMap.comp_apply,embed_bare]
  rfl

theorem raw_estimate (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w) :
    cutoffEstimate Y c β φ ψ id B ↔ original W' (thetaPlus o) (image (send k h π) B) := by
  let G := embedSeed k h
  have t : PeriodLimit ψ (pull G S) (W ∘ words G) :=
    fun w a => hW _ ((TargetBareTransport.disjoined G).mpr a)
  apply before_quotient per lim hp (seed_limit k h hS) t
  · intro x
    rw [send,LinearMap.comp_apply,embedded_adjoint,st,LinearMap.comp_apply]
  · intro w a
    have b := hl _ ((TargetBareTransport.disjoined G).mpr a)
    simpa only [Function.comp_apply,words,List.map_map,Function.comp_def,
      G,send,LinearMap.comp_apply] using b

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.send
#print axioms TargetGenerationSeeds.send_center
#print axioms TargetGenerationSeeds.send_bare
#print axioms TargetGenerationSeeds.raw_estimate
