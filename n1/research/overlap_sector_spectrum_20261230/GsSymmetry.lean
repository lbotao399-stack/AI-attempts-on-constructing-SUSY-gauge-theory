import GsRegular
import GsAction

/-!
# Vacuum preservation and invariance of the probability measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

variable {μ : Measure X}

theorem symmetry (r : Readout T g μ) : Symmetry T g μ := by
  intro α h
  haveI := r.1
  haveI := r.2.1
  let β := g.symm.trans (α.trans g)
  let σ := onSpace β
  have t (B : S) (x : X) : g (α B) x = g B (σ x) := by
    have e := point_read β (g B) x
    change g B (σ x) = g (α (g.symm (g B))) x at e
    rw [g.symm_apply_apply] at e
    exact e.symm
  refine ⟨σ,⟨⟨σ.continuous.measurable,?_⟩,t⟩,?_⟩
  · apply SectorSpectrum.unique g _ r
    refine ⟨Measure.Regular.map (μ := μ) σ,isProbabilityMeasure_map σ.continuous.measurable.aemeasurable,?_⟩
    intro B
    rw [integral_map σ.continuous.measurable.aemeasurable
      (g B).continuous.aestronglyMeasurable]
    exact (integral_congr_ae (Eventually.of_forall fun x => (t B x).symm)).trans
      ((r.2.2 (α B)).trans (h B))
  · intro τ a
    apply Homeomorph.ext
    intro x
    apply point_unique
    intro f
    obtain ⟨B,rfl⟩ := g.surjective f
    exact (a.2 B x).symm.trans (t B x)

#print axioms SectorSpectrum.symmetry
end SectorSpectrum
