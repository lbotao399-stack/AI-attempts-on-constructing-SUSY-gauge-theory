import RkField
import RkParity

/-! One conull set across all degrees and both parities. -/
noncomputable section
open MeasureTheory Filter Topology Module
namespace SectorRank

theorem common_limit : CommonLimit := by
  intro Ω J m μ prob count f z h
  exact common_moments h

theorem theorem5 : Theorem5 := by
  intro Ω D m μ prob count E addE innerE H addH innerH Q addQ modQ W addW modW φ field modes
  have fields : ∀ᵐ ω ∂μ, ∀ d p, Function.Injective (φ d p ω) :=
    ae_all_iff.mpr fun d => ae_all_iff.mpr fun p => field_injective (field d p)
  have dims : ∀ᵐ ω ∂μ, ∀ p, ¬ FiniteDimensional ℂ (H p ω) :=
    ae_all_iff.mpr fun p => parity_infinite (modes p)
  exact fields.and dims

#print axioms SectorRank.common_limit
#print axioms SectorRank.theorem5
end SectorRank
