import LiEvent
import LiClopen

/-!
# Clopen representatives of all measurable sets modulo null sets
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

theorem indicator_sets {X : Type} [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (e : A.indicator (fun _ => (1 : ℂ)) =ᵐ[μ] B.indicator (fun _ => (1 : ℂ))) :
    A =ᵐ[μ] B := by
  filter_upwards [e] with x h
  change (x ∈ A) = (x ∈ B)
  by_cases u : x ∈ A <;> by_cases v : x ∈ B <;> simp [u,v] at h ⊢

theorem indicators : IndicatorClaim := by
  intro T s X t c y m x S g μ b r o
  obtain ⟨P,p⟩ := family o
  refine ⟨⟨P,p⟩,?_⟩
  intro A a
  have e : g (P A) * g (P A) = g (P A) := by
    rw [← map_mul,(event_at s b r p a).2]
  obtain ⟨D,u,v⟩ := characteristic _ e
  have j : D =ᵐ[μ] A := indicator_sets ((Filter.EventuallyEq.of_eq v.symm).trans (p _ a))
  exact ⟨D,⟨u,j⟩,fun _ k => unique_set (full_support g s b r) k.1 u (k.2.trans j.symm)⟩

theorem idempotents [CompactSpace X] [T2Space X] [BorelSpace X]
    (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (D : S) (u : D * D = D) :
    ∃! A : Set X, IsClopen A ∧ P A = D := by
  have e : g D * g D = g D := by rw [← map_mul,u]
  obtain ⟨A,a,v⟩ := characteristic _ e
  have y : NullMeasurableSet A μ := a.2.measurableSet.nullMeasurableSet
  have h : P A = D := unique_op s b r ((p A y).trans (Filter.EventuallyEq.of_eq v.symm))
  refine ⟨A,⟨a,h⟩,fun B j => unique_set (full_support g s b r) j.1 a ?_⟩
  exact (same_event s b r p j.1.2.measurableSet.nullMeasurableSet y).mp (j.2.trans h.symm)

#print axioms SectorLInfinity.indicator_sets
#print axioms SectorLInfinity.indicators
#print axioms SectorLInfinity.idempotents
end SectorLInfinity
