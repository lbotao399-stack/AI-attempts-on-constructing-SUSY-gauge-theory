import TargetGenerationSeeds.Packed

/-! For each selected presentation the test of all labels modulo invisible differences reduces exactly to the fitted undifferentiated copy. The section is not assumed to preserve derivatives. -/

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
theorem transfer_bare (a : Words.SmearedLaws W')
    (h : IsBare X (family p N F) ι) (null : NullReference X ι c β ref)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (onto : Function.Surjective π) (hs : lifts X ι π s)
    (seed : ∀ x, baseLabel π ι x ∈ reach a (action π ι ref D s) A)
    (y : Bare) :
    ∃ x ∈ jetSpan (action π ι ref D s) A, NullOn W' ⊤ (π (ι y) - x) := by
  have move := move_lift h null (familyDiff p N F) hc hp hN hp' hφ hψ hS hW hl hs
  apply (reachable a).mp
  apply from_primary (F := F) move _ _ seed
  · intro x y e
    exact at_sites (ψ := ψ) a h (hp'.comp hψ.tendsto_atTop) hS hW onto hl
      (.of_forall fun m => .of_forall fun n => e _ _)
  · exact same_derivative a h null (familyDiff p N F) hc hp hN hp' hφ hψ hS hW hl hs

theorem coverage_iff (a : Words.SmearedLaws W')
    (h : IsBare X (family p N F) ι) (null : NullReference X ι c β ref)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (onto : Function.Surjective π) (hs : lifts X ι π s) :
    covered W' (action π ι ref D s) A ↔
      ∀ x, baseLabel π ι x ∈ reach a (action π ι ref D s) A := by
  constructor
  · exact fun k x => (reachable a).mpr (k _)
  intro seed
  have t := target_null (ψ := ψ) null (hp'.comp hψ.tendsto_atTop) hφ hS hW
    (σ := fun v => X.b (s v).1 + ι (s v).2) hs hl
  exact from_bare h onto a t (transfer_bare a h null hc hp hN hp' hφ hψ hS hW hl onto hs seed)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.transfer_bare
#print axioms TargetGenerationSeeds.coverage_iff
