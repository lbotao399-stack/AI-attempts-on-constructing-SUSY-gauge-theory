import RkClaims
import RkL2
import RkModes

/-! Obtain simultaneous independent families of all finite cardinalities. -/
noncomputable section
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace
namespace SectorRank
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Ω → Type} [∀ ω, NormedAddCommGroup (H ω)] [∀ ω, InnerProductSpace ℂ (H ω)]

theorem all_sizes (h : ModeInput μ E H) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ w : Fin n → H ω, LinearIndependent ℂ w := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨v,y,hv,m⟩ := h n
  obtain ⟨σ,_,lim⟩ := common_moments (J := Fin n × Fin n)
    (f := fun t q ω => ⟪y q ω t.1,y q ω t.2⟫_ℂ)
    (z := fun t => ⟪v t.1,v t.2⟫_ℂ) (fun t => m t.1 t.2)
  filter_upwards [lim] with ω l
  obtain ⟨k,hk⟩ := (eventual_independent (y := fun k => y (σ k) ω) hv
    (fun i j => l (i,j))).exists
  exact ⟨y (σ k) ω,hk⟩

theorem parity_infinite (h : ModeInput μ E H) :
    ∀ᵐ ω ∂μ, ¬ FiniteDimensional ℂ (H ω) := by
  exact (all_sizes h).mono fun _ => infinite_of_all_sizes

#print axioms SectorRank.all_sizes
#print axioms SectorRank.parity_infinite
end SectorRank
