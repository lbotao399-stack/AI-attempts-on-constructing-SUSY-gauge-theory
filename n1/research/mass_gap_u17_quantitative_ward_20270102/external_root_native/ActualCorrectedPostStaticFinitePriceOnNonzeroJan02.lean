import ActualCorrectedPostStaticFinitePriceJan02

/-! Sharp static post cap on the actual nonzero outer chart.
The literal original short price is identically zero outside
its outer support; no Taylor derivative of that totalization
is required there. This preserves the same all-z label sup.
Source candidate; native coimport remains pending. -/
namespace Step17Source.Occupied.Marked
noncomputable section

theorem actualCorrectedPostStaticFinitePriceOnNonzeroJan02
    (F : ℝ → ℂ → ℂ) (outer : ℝ) (ω : ℂ)
    (M0 Mflat M1 M2 : ℝ)
    (hn0 : 0 ≤ M0) (hnf : 0 ≤ Mflat)
    (hn1 : 0 ≤ M1) (hn2 : 0 ≤ M2)
    (ho : |outer| ≤ 1)
    (hProtected : outer ≠ 0 →
      ‖F 1 0‖ ≤ M0 ∧ ‖F 1 ω‖ ≤ M0 ∧
      ‖actualOldShortTaylor432 (fun s => F s 0) 0‖ ≤ Mflat ∧
      ‖actualOldShortTaylor432 (fun s => F s 0) 1‖ ≤ M1 ∧
      ‖actualOldShortTaylor432 (fun s => F s 0) 2‖ ≤ M2) :
    actualExplicitPostShortGradePriceJan02 F outer ω 1 ≤
      3*M0+Mflat+2*M1+2*M2 := by
  by_cases hz : outer = 0
  · simp only [actualExplicitPostShortGradePriceJan02, hz, if_true]
    linarith
  · obtain ⟨h0, hw, hf, h1, h2⟩ := hProtected hz
    exact actualCorrectedPostStaticFinitePriceJan02 F outer ω M0 Mflat M1 M2
      ho h0 hw hf h1 h2

end
end Step17Source.Occupied.Marked
