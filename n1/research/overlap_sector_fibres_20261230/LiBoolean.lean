import LiBalance
import LiBasic
import LiBorel

/-!
# Countable joins and the measure algebra of the full weak commutant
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

theorem null_iff (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) : P A = 0 ↔ μ A = 0 := by
  rw [← (ends s b r p).1,same_event s b r p a nullMeasurableSet_empty,ae_eq_set]
  simp

theorem subset_iff (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) (d : NullMeasurableSet B μ) :
    P A * P B = P A ↔ μ (A \ B) = 0 := by
  rw [← intersection s b r p a d,same_event s b r p (a.inter d) a,ae_eq_set]
  have v : ((A ∩ B) \ A) = ∅ := Set.diff_eq_empty.mpr Set.inter_subset_left
  have u : (A \ (A ∩ B)) = (A \ B) := by ext; simp only [mem_diff,mem_inter_iff]; tauto
  simp only [v,measure_empty,u,true_and]

theorem boolean : BooleanClaim := by
  intro T s X t c y m x S g μ b r P p
  obtain ⟨e,u⟩ := ends s b r p
  refine ⟨e,u,?_,idempotents s b r p,join s b r p⟩
  intro A a
  obtain ⟨k,l⟩ := event_at s b r p a
  exact ⟨k,l,mass s b r p a,null_iff s b r p a,complement s b r p a,
    fun _ d => ⟨intersection s b r p a d,same_event s b r p a d,subset_iff s b r p a d⟩⟩

#print axioms SectorLInfinity.null_iff
#print axioms SectorLInfinity.subset_iff
#print axioms SectorLInfinity.boolean
end SectorLInfinity
