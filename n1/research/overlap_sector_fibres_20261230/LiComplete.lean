import LiNorm

/-!
# Characterization by continuous representatives and essential suprema
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem complete : CompleteClaim := by
  intro T s _ X t k y m b S g μ a r l f
  constructor
  · intro h
    obtain ⟨B,e,_⟩ := l f h
    exact ⟨g B,e,fun F u => eq_of_ae (full_support g s a r) (u.trans e.symm)⟩
  · rintro ⟨F,u,_⟩
    apply memLp_top_of_bound (F.continuous.aestronglyMeasurable.congr u) ‖F‖
    filter_upwards [u] with x e
    rw [← e]
    exact F.norm_coe_le_norm x

theorem norm_eq {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} {F : C(X,ℂ)} {f : X → ℂ} (p : FullSupport μ)
    (h : MemLp f ∞ μ) (e : (F : X → ℂ) =ᵐ[μ] f) :
    ‖F‖ = (eLpNorm f ∞ μ).toReal := by
  have k := norm_coord (u := h.toLp f) p (e.trans h.coeFn_toLp.symm)
  rw [k,Lp.norm_def,eLpNorm_congr_ae h.coeFn_toLp]

#print axioms SectorLInfinity.complete
#print axioms SectorLInfinity.norm_eq
end SectorLInfinity
