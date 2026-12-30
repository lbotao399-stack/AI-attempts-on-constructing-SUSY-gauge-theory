import RkThermalClaim
import RkClaims
import RkFour

/-! Supply all scalar estimates from the same central isometry and heat operators. -/
noncomputable section
open MeasureTheory Filter Topology Module
namespace SectorRank
variable {Ω K E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : Lp ℂ 2 μ →ₗᵢ[ℂ] K} {D : ℝ → ℕ → K →L[ℂ] K}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Ω → Type} [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]

theorem heat_field {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {W : Ω → Type} [∀ ω, AddCommGroup (W ω)] [∀ ω, Module ℂ (W ω)]
    {φ : ∀ ω, Q →ₗ[ℂ] W ω} (h : HeatField μ J D E H φ) : FieldInput μ E H φ := by
  obtain ⟨V,a,b,c,A,π,I,F,X,onto,dim,sharp,m⟩ := h
  refine ⟨V,a,b,c,A,π,I,F,X,onto,dim,sharp,?_⟩
  intro t i j
  obtain ⟨_,hy⟩ := m t i j
  exact heat_moments hy

theorem heat_modes (h : HeatModes μ J D E H) : ModeInput μ E H := by
  intro n
  obtain ⟨v,y,ind,m⟩ := h n
  refine ⟨v,y,ind,?_⟩
  intro i j
  obtain ⟨_,hy⟩ := m i j
  exact heat_moments hy

#print axioms SectorRank.heat_field
#print axioms SectorRank.heat_modes
end SectorRank
