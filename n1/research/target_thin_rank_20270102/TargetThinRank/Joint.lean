import TargetThinRank.Raw

/-! The exact dimension test, with arbitrarily late cutoffs at arbitrarily late periods. A common test plane is needed only for a finite menu. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable [FiniteDimensional ℂ E]

theorem rank_iff (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (T : I → Experiment X.R E) (ν : ℕ) :
    ν ≤ Module.finrank ℂ (nullSpace W₀ T) ↔
      ∀ s : Finset I, ∀ δ : ℝ, 0 < δ → ∃ᶠ i in atTop, ∃ᶠ j in atTop,
        ∃ Y : Submodule ℂ E, ν ≤ Module.finrank ℂ Y ∧
          passes (measurements X c β φ ψ T (i,j)) s δ Y := by
  have a : ∀ r, Tendsto (fun k => measurements X c β φ ψ T k r)
      stages (𝓝 (scaled W₀ (T r))) := fun r => limit_scaled hS hW grow (T r)
  haveI : stages.NeBot := by
    constructor
    intro h
    have b : ∀ᶠ _ in stages, False := by rw [h]; simp
    rw [stages,eventually_curry_iff] at b
    obtain ⟨_,t⟩ := b.exists
    exact t.exists.choose_spec
  change ν ≤ Module.finrank ℂ (common (fun r => scaled W₀ (T r))) ↔ _
  rw [← exact_rank a]
  unfold feasible stages
  simp only [frequently_curry_iff]

end
end TargetThinRank

#print axioms TargetThinRank.rank_iff
