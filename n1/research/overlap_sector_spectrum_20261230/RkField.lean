import RkClaims
import RkLimits
import RkFinite
import RkRank
import RkInject

/-! On one conull set, the only null vectors are the original field equations. -/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
namespace SectorRank
variable {Ω E Q : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Ω → Type} [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]
    [AddCommGroup Q] [Module ℂ Q]
    {W : Ω → Type} [∀ ω, AddCommGroup (W ω)] [∀ ω, Module ℂ (W ω)]

theorem field_injective {φ : ∀ ω, Q →ₗ[ℂ] W ω} (h : FieldInput μ E H φ) :
    ∀ᵐ ω ∂μ, Function.Injective (φ ω) := by
  obtain ⟨V,addV,modV,finV,A,π,I,F,X,onto,dim,sharp,m⟩ := h
  let b := finBasis ℂ V
  obtain ⟨s,ker⟩ := finite_profiles b F
  obtain ⟨σ,_,lim⟩ := gram_limit b s F X m
  have good : ∀ᵐ ω ∂μ, ∀ q, ∀ a : ↥s, ∀ v,
      φ ω (π (I q v)) = 0 → X q ω a v = 0 :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun a => sharp q a
  filter_upwards [lim,good] with ω l hw
  obtain ⟨k,hk⟩ := (kernel_upper (G := gram b s F)
    (g := fun k => gram b s (X (σ k) ω)) l).exists
  rw [ker,← dim] at hk
  apply injective_of_kernel π onto (φ ω) (I (σ k)) (gram b s (X (σ k) ω)) _ hk
  intro v hv
  exact (gram_kernel b s (X (σ k) ω) v).mpr fun a ha => hw (σ k) ⟨a,ha⟩ v hv

#print axioms SectorRank.field_injective
end SectorRank
