import TargetGenerationSeeds.Centered

/-! The list of seed words can be chosen on the whole grid, before subsequence selection. Drop any word whose off-center column eventually vanishes on the original arrays. -/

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
def active (F : Seeds) : Set (List Letter) :=
  {l | ¬ ∀ᶠ m in atTop, ∀ᶠ n in atTop, orbit (F m n) (extra l) = 0}

def needed (π : X.R →ₗ[ℂ] V) (ι : Bare →ₗ[ℂ] X.R) (J : Set (List Letter)) : Set V :=
  Set.range (center π) ∪ (baseLabel π ι ∘ extra) '' J

theorem inactive (a : Words.SmearedLaws W') (h : IsBare X (family p N F) ι)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (onto : Function.Surjective π) {l : List Letter} (g : l ∉ active F) :
    baseLabel π ι (extra l) ∈ invisible a := by
  have z : ∀ᶠ m in atTop, ∀ᶠ n in atTop, orbit (F m n) (extra l) = 0 :=
    not_not.mp g
  have e : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      family p N F (ψ m) (φ n) (code [] (extra l)) = family p N F (ψ m) (φ n) 0 := by
    filter_upwards [hψ.tendsto_atTop.eventually z] with m r
    filter_upwards [hφ.tendsto_atTop.eventually r] with n q
    rw [family_path,map_zero]
    exact q
  simpa only [baseLabel,LinearMap.comp_apply,map_zero,sub_zero] using
    at_sites (ψ := ψ) a h (hp'.comp hψ.tendsto_atTop) hS hW onto hl e

theorem testing (a : Words.SmearedLaws W')
    (h : IsBare X (family p N F) ι) (null : NullReference X ι c β reference)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (onto : Function.Surjective π) (hs : lifts X ι π s)
    (live : active F ⊆ J) :
    covered W' (action π ι reference D s) A ↔
      needed π ι J ⊆ reach a (action π ι reference D s) A := by
  rw [reduced a h null hc hp hN hp' hφ hψ hS hW hl onto hs]
  constructor
  · rintro ⟨b,d⟩ _ (⟨x,rfl⟩|⟨l,_,rfl⟩)
    · exact b x
    · exact d l
  · intro g
    refine ⟨fun x => g (Or.inl ⟨x,rfl⟩),fun l => ?_⟩
    by_cases hlive : l ∈ active F
    · exact g (Or.inr ⟨l,live hlive,rfl⟩)
    · have e := inactive a h hp' hφ hψ hS hW hl onto hlive
      exact (le_sup_right : invisible a ≤ reach a (action π ι reference D s) A) e

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.active
#print axioms TargetGenerationSeeds.needed
#print axioms TargetGenerationSeeds.inactive
#print axioms TargetGenerationSeeds.testing
