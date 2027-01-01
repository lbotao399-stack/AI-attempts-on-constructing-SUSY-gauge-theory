import TargetGenerationSeeds.Inner

/-! Pass from fixed periods to the selected infinite-volume value. Only cofinally many outer samples need a fit and the cutoff indices at different periods need not agree. -/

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
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {K : Set (I → ℂ)}
def occurs (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ) (v : Bare) (x : I → Bare)
    (K : Set (I → ℂ)) : Prop :=
  ∃ᶠ m in atTop, ∃ᶠ n in atTop, ∃ r ∈ K,
    mix (ψ m) (φ n) v = ∑ j, r j • mix (ψ m) (φ n) (x j)

theorem outer (h : IsBare X mix ι) (hc : IsCutoff c)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (compact : IsCompact K) (e : occurs mix φ ψ v x K) :
    ∃ r ∈ K, ∀ (u w : Word X.R) (f : Test), Disjoined (u ++ (ι v,f)::w) →
      W (u ++ (ι v,f)::w) = ∑ j, r j * W (u ++ (ι (x j),f)::w) := by
  have fit : ∃ᶠ m in atTop, ∃ r ∈ K, relations X ι v x S (ψ m) r :=
    Filter.Frequently.mono e (fun _ a => inner h hc hS compact a)
  obtain ⟨r,hr,g⟩ := readings (R := fun m => relations X ι v x S (ψ m)) compact fit
  refine ⟨r,hr,?_⟩
  intro u w f b
  apply g _ (fun j m => S (ψ m) (u ++ (ι (x j),f)::w)) _ _
    (hW _ b) (fun j => hW _ (same_place b _))
  filter_upwards [TargetLabelMotion.eventual_separation hp b] with m hm
  exact fun r' a => a u w f hm

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.occurs
#print axioms TargetGenerationSeeds.outer
