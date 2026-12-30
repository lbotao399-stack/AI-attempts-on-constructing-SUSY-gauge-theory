import SdOntoClaim
import SdMeasure

/-!
# Surjectivity of the pullback on essentially bounded functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

open scoped ENNReal

theorem bounded : BoundedClaim := by
  intro T X Y t m n S g μ ν π r z d J h
  let P := (Lp.compMeasurePreservingₗᵢ ℂ π r.1 : Lp ℂ ∞ ν →ₗᵢ[ℂ] Lp ℂ ∞ μ)
  have a (f : Lp ℂ ∞ ν) : P f =ᵐ[μ] f ∘ π := Lp.coeFn_compMeasurePreserving f r.1
  have onto : Function.Surjective P := by
    intro f
    have v := d.2.1 (J f)
    refine ⟨v.toLp _,Lp.ext ?_⟩
    have m := r.1.quasiMeasurePreserving.ae_eq_comp v.coeFn_toLp
    exact (((a _).trans m).trans (d.1 _)).trans (h _)
  let K := (LinearIsometryEquiv.ofSurjective P onto).trans J
  have e (f : Lp ℂ ∞ ν) : (g (K f) : X → ℂ) =ᵐ[μ] f ∘ π := (h (P f)).trans (a f)
  refine ⟨K,⟨?_,e⟩,?_⟩
  · intro f
    exact (pull_eq r.1 (measured _) (Lp.stronglyMeasurable f).measurable).mpr
      ((d.1 _).trans (e f))
  · intro L l
    apply LinearIsometryEquiv.ext
    intro f
    obtain ⟨u,hu⟩ := J.surjective (L f)
    have e' : u = P f := by
      apply Lp.ext
      have t := (h u).symm
      rw [hu] at t
      exact (t.trans (l.2 f)).trans (a f).symm
    rw [← hu,e']
    rfl

#print axioms StandardSpectrum.bounded
end StandardSpectrum
