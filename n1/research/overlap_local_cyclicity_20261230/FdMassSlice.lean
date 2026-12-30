import FdMassTime
import FdMassSteps

/-!
# The exact integrated spatial seminorm is finite and controlled on Schwartz space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

theorem integrated_slice : SliceClaim := by
  intro j
  obtain ⟨C,P,c,b⟩ := grid_decay j
  have p : 0 ≤ ∫ t, decayTime t := integral_nonneg decay_pos
  refine ⟨(∫ t, decayTime t) * C,P,mul_nonneg p c,fun f => ?_⟩
  have q : Continuous (fun t => gridMass j (spatialSlice t f)) :=
    (translated_mass j f).comp clock_cont.neg
  have u := (decay_integrable.mul_const C).mul_const (sn P f)
  have t : Integrable (fun t => gridMass j (spatialSlice t f)) := by
    refine u.mono' q.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mass_nonneg _ _)]
    exact b f y
  refine ⟨q,t,slice_pos _ _,(integral_mono t u (b f)).trans_eq ?_⟩
  rw [integral_mul_const,integral_mul_const]

#print axioms FieldReconstruction.integrated_slice
end FieldReconstruction
