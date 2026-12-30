import RkData

/-! A Hilbert-space input for (14) with central indicators as the only tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace SectorRank

variable {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def CentralTests (J : Lp ℂ 2 μ →ₗᵢ[ℂ] K) (Y : K) (f : Ω → ℂ) : Prop :=
  Integrable f μ ∧ ∀ (s : Set Ω) (hs : MeasurableSet s),
    (∫ ω in s, f ω ∂μ) = ⟪J (indicatorConstLp 2 hs (measure_ne_top μ s) 1), Y⟫_ℂ

def HeatData (J : Lp ℂ 2 μ →ₗᵢ[ℂ] K) (Y : ℕ → K)
    (D : ℝ → ℕ → K →L[ℂ] K) (f : ℕ → Ω → ℂ) (z : ℂ) : Prop :=
  (∀ q, CentralTests J (Y q) (f q)) ∧
  (∀ T, 0 ≤ T → ∀ q, ∀ v, D T q (J v) = J v) ∧
  (∀ T, 0 ≤ T → ∀ q, ∀ x y, ⟪x,D T q y⟫_ℂ = ⟪D T q x,y⟫_ℂ) ∧
  Tendsto (fun q => ⟪J (indicatorConstLp 2 MeasurableSet.univ
    (measure_ne_top μ Set.univ) 1), Y q⟫_ℂ) atTop (𝓝 z) ∧
  ∃ L : ℝ → ℝ, (∀ T, 0 ≤ T → Tendsto (fun q => ‖D T q (Y q)‖ ^ 2) atTop (𝓝 (L T))) ∧
    Tendsto L atTop (𝓝 (‖z‖ ^ 2))

#print axioms SectorRank.CentralTests
#print axioms SectorRank.HeatData
end SectorRank
