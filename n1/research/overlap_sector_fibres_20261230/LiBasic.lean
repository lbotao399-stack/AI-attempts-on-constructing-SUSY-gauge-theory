import LiEvent

/-!
# Complements, intersections, the empty set and the whole space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {P : Set X → S} {A B : Set X}

theorem ends (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) : P ∅ = 0 ∧ P univ = 1 := by
  constructor
  · apply unique_op s b r
    rw [map_zero]
    filter_upwards [p _ nullMeasurableSet_empty] with x h
    simpa using h
  · apply unique_op s b r
    rw [map_one]
    filter_upwards [p _ nullMeasurableSet_univ] with x h
    simpa using h

theorem intersection (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) (d : NullMeasurableSet B μ) :
    P (A ∩ B) = P A * P B := by
  apply unique_op s b r
  rw [map_mul]
  filter_upwards [p _ (a.inter d),p _ a,p _ d] with x u v w
  rw [ContinuousMap.mul_apply,u,v,w]
  by_cases i : x ∈ A <;> by_cases j : x ∈ B <;> simp [i,j]

theorem complement (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) :
    P Aᶜ = 1 - P A := by
  apply unique_op s b r
  rw [show g (1 - P A) = g 1 - g (P A) from g.toRingEquiv.map_sub _ _,map_one]
  filter_upwards [p _ a.compl,p _ a] with x u v
  rw [ContinuousMap.sub_apply,u,v]
  by_cases i : x ∈ A <;> simp [i]

#print axioms SectorLInfinity.ends
#print axioms SectorLInfinity.intersection
#print axioms SectorLInfinity.complement
end SectorLInfinity
