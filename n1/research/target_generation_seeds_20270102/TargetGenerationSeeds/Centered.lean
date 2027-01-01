import TargetGenerationSeeds.Complement

/-! Identify the fitted centered part with the physical target insertions. This comparison is for the selected limits and does not identify two different raw labels. -/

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
def center (π : X.R →ₗ[ℂ] V) (l : Index) : V :=
  π (X.b (TargetReconstruction.unit l.val))

theorem ref_null (a : Words.SmearedLaws W')
    (h : IsBare X (family p N F) ι) (null : NullReference X ι c β reference)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (u : Field → ℂ) :
    π (X.b u) - baseLabel π ι (reference u) ∈ invisible a := by
  have surj := onto
  choose σ r using surj
  have t : π (X.b u) - π (ι (reference u)) ∈ invisible a :=
    target_null (ψ := ψ) null hp hφ hS hW r hl u
  have b : π (ι (reference u)) - baseLabel π ι (reference u) ∈ invisible a := by
    apply at_sites (ψ := ψ) a h hp hS hW onto hl
    refine .of_forall fun m => .of_forall fun n => ?_
    rw [family_reference,family_path]
    rfl
  simpa only [sub_add_sub_cancel] using (invisible a).add_mem t b

theorem reduced (a : Words.SmearedLaws W')
    (h : IsBare X (family p N F) ι) (null : NullReference X ι c β reference)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (onto : Function.Surjective π) (hs : lifts X ι π s) :
    covered W' (action π ι reference D s) A ↔
      (∀ l, center π l ∈ reach a (action π ι reference D s) A) ∧
      ∀ l, baseLabel π ι (extra l) ∈ reach a (action π ι reference D s) A := by
  rw [coverage_iff a h null hc hp hN hp' hφ hψ hS hW hl onto hs]
  have k := ref_null (ψ := ψ) a h null (hp'.comp hψ.tendsto_atTop) hφ hS hW onto hl
  constructor
  · intro b
    exact ⟨fun l => exchange a (k _) (b _),fun l => b _⟩
  · rintro ⟨u,v⟩
    apply split_all v
    intro l
    apply exchange a _ (u l)
    rw [← neg_sub]
    exact (invisible a).neg_mem (k _)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.center
#print axioms TargetGenerationSeeds.ref_null
#print axioms TargetGenerationSeeds.reduced
