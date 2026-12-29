import D4Bridge.CommonScalar
import D4Bridge.SectorSquare

/-! Apply the compensated estimate to the same scalar that is tested by the vacuum and charge. In particular the size of the chiral mean has one common lower bound over the central measure. -/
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

theorem sector_price (g d : ℕ → ℕ → ℝ) (G : ℝ) (p : ℕ → ℕ)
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
    (readings : ∀ᵐ t ∂ν, hasReadings (Z t) (ρ t) (tag t) (v t)) :
    0 < ∑ j, mass j ∧ δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ξ.re ∧
      0 < ξ.re ∧ ξ.im = 0 ∧
    (∀ᵐ t ∂ν, v t ^ 2 = ξ ∧ v t ≠ 0 ∧
      δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ‖v t‖ ^ 2 ∧ sectorConclusion (Z t)) := by
  obtain ⟨hms,hl,hp,hi⟩ := bound u hu R κ δ hk hd vac pair raw r cut mass hn limit
  have ha := sector_square Z ρ tag hp v hv K hK test Ω Φ qY ring pairing vacuum
    kill action cov readings
  refine ⟨hms,hl,hp,hi,?_⟩
  filter_upwards [ha] with t ht
  refine ⟨ht.1,ht.2.1,?_,ht.2.2⟩
  rw [← norm_pow,ht.1]
  exact hl.trans (Complex.re_le_norm ξ)

#print axioms XuGap.NativeSchwartz.sector_price
end XuGap.NativeSchwartz
