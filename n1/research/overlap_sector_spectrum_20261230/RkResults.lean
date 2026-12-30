import RkHeatClaim
import RkClaims

/-! Additional statements, independent of the proofs and the ambient research library. -/
noncomputable section
open MeasureTheory Filter Topology Module
namespace SectorRank

def Estimate14 : Prop :=
  ∀ {Ω K : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Lp ℂ 2 μ →ₗᵢ[ℂ] K) (Y : ℕ → K) (D : ℝ → ℕ → K →L[ℂ] K)
    (f : ℕ → Ω → ℂ) (z : ℂ), HeatData J Y D f z →
    (∀ T, 0 ≤ T → ∀ q, (∫ ω, ‖f q ω‖ ^ 2 ∂μ) =
      ‖J.toContinuousLinearMap.adjoint (Y q)‖ ^ 2 ∧
      ‖J.toContinuousLinearMap.adjoint (Y q)‖ ^ 2 ≤ ‖D T q (Y q)‖ ^ 2) ∧
    Moments μ f z

def VanishingError : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℂ) (z : ℂ), Moments μ f z →
    Tendsto (fun q => ∫ ω, ‖f q ω - z‖ ^ 2 ∂μ) atTop (𝓝 0)

def FiniteTests : Prop :=
  ∀ {V E ι A : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (b : Basis ι ℂ V) (F : A → V →ₗ[ℂ] E),
    ∃ s : Finset A, LinearMap.ker (gram b s F) = nullSpace F

def StableRank : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (G : V →ₗ[ℂ] W) (g : ℕ → V →ₗ[ℂ] W),
    (∀ v, Tendsto (fun q => g q v) atTop (𝓝 (G v))) →
    ∀ᶠ q in atTop, finrank ℂ (LinearMap.range G) ≤ finrank ℂ (LinearMap.range (g q)) ∧
      finrank ℂ (LinearMap.ker (g q)) ≤ finrank ℂ (LinearMap.ker G)

#print axioms SectorRank.Estimate14
#print axioms SectorRank.VanishingError
#print axioms SectorRank.FiniteTests
#print axioms SectorRank.StableRank
end SectorRank
