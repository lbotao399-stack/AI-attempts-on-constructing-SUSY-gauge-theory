import RkCentral
import RkHeat

/-! From heat-tested four-point data to scalar input for the simultaneous limit. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace SectorRank
variable {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : Lp ℂ 2 μ →ₗᵢ[ℂ] K} {Y : ℕ → K} {D : ℝ → ℕ → K →L[ℂ] K}
  {f : ℕ → Ω → ℂ} {z : ℂ}

theorem heat_moments (h : HeatData J Y D f z) : Moments μ f z := by
  obtain ⟨tests,fix,sym,mean,L,uv,free⟩ := h
  refine ⟨fun q => (tests q).1,fun q => (projected_moment (tests q)).1,?_,
    (fun T q => ‖D T q (Y q)‖ ^ 2),L,?_,uv,free⟩
  · apply mean.congr
    intro q
    simpa only [setIntegral_univ] using ((tests q).2 Set.univ MeasurableSet.univ).symm
  · intro T hT q
    rw [(projected_moment (tests q)).2]
    exact heat_estimate J (Y q) (D T q) (fix T hT q) (sym T hT q)

#print axioms SectorRank.heat_moments
end SectorRank
