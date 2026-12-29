import D4Bridge.SectorReadings
import XuGap.NativeSectorChiralSquare947

/-! Test the central ring on its own Hilbert space. Intersect all full-measure requirements before choosing a single positive energy in each selected sector. -/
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

theorem sector_square {ξ : ℂ} (pos : 0 < ξ.re)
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
    ∀ᵐ t ∂ν, v t ^ 2 = ξ ∧ v t ≠ 0 ∧ sectorConclusion (Z t) := by
  have hs := NativeSectorChiralSquare947.actual_sector_square ν v ξ hv K hK
    test Ω Φ qY ring pairing vacuum kill
  have hn := NativeSectorChiralSquare947.actual_sector_nonzero ν v ξ pos hs
  filter_upwards [hs,hn,action,cov,readings] with t s n a c r
  exact ⟨s,n,readings_threshold (Z t) (ρ t) (tag t)
    (label_threshold_of_covariance (Z t) (ρ t) (tag t) c a) n r⟩

#print axioms XuGap.NativeSchwartz.sector_square
end XuGap.NativeSchwartz
