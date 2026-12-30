import RkResults
import RkFour
import RkVariance
import RkFinite
import RkRank

/-! Public interfaces for the intermediate results. -/
noncomputable section
open MeasureTheory Filter Topology Module
namespace SectorRank

theorem estimate14 : Estimate14 := by
  intro Ω K m μ prob add inner complete J Y D f z h
  refine ⟨?_,heat_moments h⟩
  intro T ht q
  exact ⟨(projected_moment (h.1 q)).2,
    heat_estimate J (Y q) (D T q) (h.2.1 T ht q) (h.2.2.1 T ht q)⟩

theorem vanishing_error : VanishingError := by
  intro Ω m μ prob f z h
  exact variance h

theorem finite_tests : FiniteTests := by
  intro V E ι A a m d n i t b F
  exact finite_profiles b F

theorem stable_rank : StableRank := by
  intro V W a m d n s G g h
  exact (rank_lower h).and (kernel_upper h)

#print axioms SectorRank.estimate14
#print axioms SectorRank.vanishing_error
#print axioms SectorRank.finite_tests
#print axioms SectorRank.stable_rank
end SectorRank
