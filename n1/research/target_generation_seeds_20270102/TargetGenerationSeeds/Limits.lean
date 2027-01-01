import TargetGenerationSeeds.Outer

/-! A single coefficient vector identifies the projected label in every pair of exterior words. The difference is invisible on all separated words. -/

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
theorem compressed (a : Words.SmearedLaws W') (h : IsBare X mix ι) (hc : IsCutoff c)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (compact : IsCompact K) (e : occurs mix φ ψ v x K) :
    ∃ r ∈ K, π (ι v) - (∑ j, r j • π (ι (x j))) ∈ invisible a := by
  obtain ⟨r,hr,g⟩ := outer h hc hp hS hW compact e
  refine ⟨r,hr,(same a).mpr ?_⟩
  intro u w f b
  choose σ z using onto
  let pull := fun t : Word V => t.map fun p => (σ p.1,p.2)
  let y := fun l => pull u ++ (ι l,f) :: pull w
  have pr (l) : ((y l).map fun t => (π t.1,t.2)) = u ++ (π (ι l),f) :: w := by
    simp [y,pull,Function.comp_def,z]
  have sep (l) : Disjoined (y l) :=
    unproject π _ ((pr l).symm ▸ same_place b (π (ι l)))
  have val (l) : insertLabel a b (π (ι l)) = W (y l) := by
    change W' (u ++ (π (ι l),f) :: w) = _
    rw [← pr l,hl _ (sep l)]
  change insertLabel a b (π (ι v)) = insertLabel a b (∑ j, r j • π (ι (x j)))
  simp only [map_sum,map_smul,smul_eq_mul,val]
  exact g _ _ _ (sep v)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.compressed
