import TargetGenerationSeeds.Envelope

/-! An eventual site identity yields membership in the invisible space in every exterior context. The two nested eventualities allow both starting indices to vary with the fixed label pair. -/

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
theorem equal_site (h : IsBare X mix ι) {m n : ℕ} {x y : Bare}
    (e : mix m n x = mix m n y) (u v : Word X.R) (f : Test) :
    X.value c β m n (u ++ (ι x,f) :: v) = X.value c β m n (u ++ (ι y,f) :: v) := by
  simp only [RawArray.value,List.map_append,List.map_cons,X.parity,h.field,e]

theorem at_sites
    (a : Words.SmearedLaws W') (h : IsBare X mix ι)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {x y : Bare} (e : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      mix (ψ m) (φ n) x = mix (ψ m) (φ n) y) :
    π (ι x) - π (ι y) ∈ invisible a := by
  apply (same a).mpr
  intro u v f b
  choose σ r using onto
  let pull := fun w : Word V => w.map fun z => (σ z.1,z.2)
  let w := fun z => pull u ++ (ι z,f) :: pull v
  have pr (z) : ((w z).map fun t => (π t.1,t.2)) = u ++ (π (ι z),f) :: v := by
    simp [w,pull,Function.comp_def,r]
  have d (z) : Disjoined (w z) :=
    unproject π _ ((pr z).symm ▸ same_place b (π (ι z)))
  rw [← pr x,← pr y,hl _ (d x),hl _ (d y)]
  apply tendsto_nhds_unique_of_eventuallyEq (hW _ (d x)) (hW _ (d y))
  filter_upwards [TargetLabelMotion.eventual_separation hp (d x),
    TargetLabelMotion.eventual_separation hp (d y),e] with m hx hy em
  exact tendsto_nhds_unique_of_eventuallyEq (hS _ _ hx) (hS _ _ hy)
    (em.mono fun n hn => equal_site h hn _ _ _)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.equal_site
#print axioms TargetGenerationSeeds.at_sites
