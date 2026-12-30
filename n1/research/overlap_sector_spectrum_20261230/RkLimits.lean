import RkL2
import RkGram
import RkExtend

/-! A single exceptional null set for every entry and every test vector. -/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
namespace SectorRank
variable {Ω V ι A E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Module ℂ V] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Ω → Type} [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]

theorem gram_limit (b : Basis ι ℂ V) (s : Finset A)
    (F : A → V →ₗ[ℂ] E) (X : ℕ → ∀ ω, A → V →ₗ[ℂ] H ω)
    (h : ∀ a i j, Moments μ (fun q ω => ⟪X q ω a (b i), X q ω a (b j)⟫_ℂ)
      ⟪F a (b i), F a (b j)⟫_ℂ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ ω ∂μ, ∀ v,
      Tendsto (fun k => gram b s (X (σ k) ω) v) atTop (𝓝 (gram b s F v)) := by
  classical
  obtain ⟨σ,hs,lim⟩ := common_moments (J := (↥s × ι × ι))
    (f := fun t q ω => ⟪X q ω t.1 (b t.2.1), X q ω t.1 (b t.2.2)⟫_ℂ)
    (z := fun t => ⟪F t.1 (b t.2.1), F t.1 (b t.2.2)⟫_ℂ)
    (fun t => h t.1 t.2.1 t.2.2)
  refine ⟨σ,hs,?_⟩
  filter_upwards [lim] with ω hω
  apply pointwise_of_basis b (g := fun k => gram b s (X (σ k) ω))
  intro j
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [gram_apply]
  exact tendsto_finset_sum s (fun a ha => hω (⟨a,ha⟩,i,j))

#print axioms SectorRank.gram_limit
end SectorRank
