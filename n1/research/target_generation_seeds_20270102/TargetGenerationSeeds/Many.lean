import TargetGenerationSeeds.Compact

/-! Compactness is needed only in the coefficient space. The family of simultaneous readings may be uncountable. Its separation threshold may depend on each reading. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetGenerationWords
variable {I : Type} [Fintype I]
theorem readings {K : Set (I → ℂ)} (compact : IsCompact K)
    {R : ℕ → (I → ℂ) → Prop} (h : ∃ᶠ n in atTop, ∃ r ∈ K, R n r) :
    ∃ r ∈ K, ∀ (g : ℕ → ℂ) (f : I → ℕ → ℂ) (a : ℂ) (b : I → ℂ),
      Tendsto g atTop (𝓝 a) → (∀ j, Tendsto (f j) atTop (𝓝 (b j))) →
      (∀ᶠ n in atTop, ∀ u, R n u → g n = ∑ j, u j * f j n) →
      a = ∑ j, r j * b j := by
  obtain ⟨r,hr,t,v,top,lim,fit⟩ := follow compact h
  refine ⟨r,hr,?_⟩
  intro g f a b x y law
  exact evaluate top lim x y ((top.eventually law).mono fun n hn => hn _ (fit n))

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.readings
