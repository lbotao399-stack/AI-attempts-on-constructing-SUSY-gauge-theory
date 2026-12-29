import D4Bridge.DiagonalUniform
import D4Bridge.RosterThreshold

/-! After selecting the periods with common_scalar, test uniformity by the diagonal probability differences at positive rational thresholds. The same aggregate scalar and same vacuum measure enter throughout. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {J : Ξ → JointSpectrum H} (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (ρ : Ξ → Λ →* Module.End ℂ W) (tag : ∀ t i, (Z t).fields.parity i = i.1)

theorem diagonal_threshold (g d : ℕ → ℕ → ℝ) (G : ℝ) (p : ℕ → ℕ)
    (bound : rosterLower g d G p)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (R : Type) [Fintype R] (κ δ : ℝ) (hk : 0 < κ) (hd : 0 < δ)
    (vac : ℕ → ℕ → ℝ) (pair : R → ℕ → ℕ → ℝ)
    (raw : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 0 < vac n k ∧
      δ * (κ - d (p (u n)) k) * Real.exp (-g (p (u n)) k) * vac n k ≤ ∑ j, pair j n k)
    (r : R → ℕ → ℝ)
    (cut : ∀ᶠ n in atTop, ∀ j, Tendsto (fun k => pair j n k / vac n k) atTop (𝓝 (r j n)))
    (mass : R → ℝ) (hn : ∀ j, 0 ≤ mass j) {ξ : ℂ}
    (limit : ∀ j, Tendsto (fun n => (r j n : ℂ)) atTop (𝓝 (ξ * (mass j : ℂ))))
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [IsFiniteMeasure ν]
    (v : Ξ → ℂ) (hv : AEMeasurable v ν) (K : ℝ)
    (hK : ∀ᵐ t ∂ν, ‖v t‖ ≤ K)
    (test Ω : H₀) (Φ qY : ℕ → H₀)
    (ring : Tendsto (fun n => Φ n - ξ • Ω - qY n) atTop (𝓝 0))
    (pairing : ∀ᶠ n in atTop, ⟪test,Φ n⟫_ℂ =
      ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t * v t^2 ∂ν)
    (vacuum : ⟪test,Ω⟫_ℂ = ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t ∂ν)
    (kill : ∀ᶠ n in atTop, ⟪test,qY n⟫_ℂ = 0)
    [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]
    (action : ∀ᵐ t ∂ν, (Z t).mix = actualTaggedOriginalMix (ρ t))
    (cov : ∀ᵐ t ∂ν, ∀ g i (f : SpaceTest), HasCompactSupport ⇑f →
      ∀ x : (J t).resolution.smooth, (Z t).action.transform g (((Z t).fields.smear i f).act x) =
        ((Z t).fields.smear (i.1,ρ t g i.2) (actualShapePush ((Z t).action.position g) f)).act
          ((Z t).action.transform g x))
    (readings : ∀ᵐ t ∂ν, hasReadings (Z t) (ρ t) (tag t) (v t))
    (w : Ξ → ℕ → H) (dense : ∀ᵐ t ∂ν, DenseRange (w t))
    (hc : ∀ n i : ℕ, Measurable fun t =>
      ‖(J t).cut ((n:ℝ)+1)⁻¹ (w t i)‖ ^ 2 - ‖(J t).cut 0 (w t i)‖ ^ 2) :
    0 < ∑ j, mass j ∧ δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ξ.re ∧
      0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ t ∂ν, v t ^ 2 = ξ ∧ v t ≠ 0 ∧
      δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ‖v t‖ ^ 2 ∧ sectorConclusion (Z t)) ∧
    Tendsto (fun n => ν (energySet J n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (diagonalMass J w ν) atTop (𝓝 0) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) r) ↔
      ∃ n, diagonalMass J w ν n = 0) := by
  obtain ⟨hms,hl,hp,hi,ht⟩ := sector_price Z ρ tag g d G p bound u hu R κ δ hk hd vac pair raw r cut mass hn limit
    v hv K hK test Ω Φ qY ring pairing vacuum kill action cov readings
  have hs := ht.mono (fun _ h => h.2.2.2)
  have h := diagonal_limit J w dense hc Z hs
  exact ⟨hms,hl,hp,hi,ht,h.1,h.2,diagonal_threshold_iff J w dense hc Z hs⟩

#print axioms XuGap.NativeSchwartz.diagonal_threshold
end XuGap.NativeSchwartz
