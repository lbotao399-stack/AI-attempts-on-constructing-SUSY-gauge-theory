import TargetThinRank.Canonical

/-! A dimension criterion stated purely in terms of the two original raw integral residuals on fixed finite menus. -/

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

theorem integral_iff (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (T : I → Experiment X.R E) (ν : ℕ) :
    ν ≤ Module.finrank ℂ (nullSpace W₀ T) ↔
      ∀ s : Finset I, ∀ δ : ℝ, 0 < δ → ∃ᶠ i in atTop, ∃ᶠ j in atTop,
        ∃ Y : Submodule ℂ E, ν ≤ Module.finrank ℂ Y ∧ hits X c β (ψ i) (φ j) T s δ Y := by
  constructor
  · intro dim s δ d
    have h := full_plane hc hS hW grow T s d
    rw [stages,eventually_curry_iff] at h
    exact h.frequently.mono fun i t => t.frequently.mono fun j b => ⟨_,dim,b⟩
  · intro a
    apply (rank_iff hS hW grow T ν).mpr
    intro s δ d
    apply (a s δ d).mono
    intro i h
    apply h.mono
    rintro j ⟨Y,dim,b⟩
    exact ⟨Y,dim,test hc b⟩

end
end TargetThinRank

#print axioms TargetThinRank.integral_iff
