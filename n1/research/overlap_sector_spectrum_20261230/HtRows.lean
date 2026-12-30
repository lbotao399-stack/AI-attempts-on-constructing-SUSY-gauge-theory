import HtBlocks
import HtComparison
import RkThermalClaim

/-! Translate the actual sector comparisons to the rank theorem inputs. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory SectorSpectrum CyclicSpectrum SectorRank
namespace SectorHeat
variable {T : Theory} {X E : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}
  {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
  {B : T.U.BorelCalculus} {a : ℕ → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : X → Type} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

theorem field_rows {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {φ : ∀ x, Q →ₗ[ℂ] W x} (u : Realization T g μ U) (ha : ∀ q, 0 ≤ a q)
    (h : FieldUV μ U B a E H φ) : HeatField μ U (propagate B a) E H φ := by
  obtain ⟨V,ad,modV,fin,A,π,I,F,Z,onto,dim,sharp,m⟩ := h
  refine ⟨V,ad,modV,fin,A,π,I,F,Z,onto,dim,sharp,?_⟩
  intro t i j
  obtain ⟨Y,uv,e⟩ := m t i j
  exact ⟨Y,heat_data u ha uv e⟩

theorem mode_rows (u : Realization T g μ U) (ha : ∀ q, 0 ≤ a q)
    (h : ModesUV μ U B a E H) : HeatModes μ U (propagate B a) E H := by
  intro n
  obtain ⟨v,y,hv,m⟩ := h n
  refine ⟨v,y,hv,?_⟩
  intro i j
  obtain ⟨Y,uv,e⟩ := m i j
  exact ⟨Y,heat_data u ha uv e⟩

#print axioms SectorHeat.field_rows
#print axioms SectorHeat.mode_rows
end SectorHeat
