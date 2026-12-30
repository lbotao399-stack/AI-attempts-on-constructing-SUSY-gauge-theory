import LiSets
import LiUniform

/-!
# Indicator operators and projections supported on clopen sets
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

theorem family (q : Onto T g μ) : ∃ P, Events T g μ P := by
  have y (A : Set X) : ∃ B : S, NullMeasurableSet A μ →
      (g B : X → ℂ) =ᵐ[μ] A.indicator (fun _ => (1 : ℂ)) := by
    by_cases h : NullMeasurableSet A μ
    · have m : MemLp (A.indicator (fun _ => (1 : ℂ))) ∞ μ := by
        apply memLp_top_of_bound (aemeasurable_const.indicator₀ h).aestronglyMeasurable 1
        exact .of_forall fun x => by by_cases k : x ∈ A <;> simp [k]
      obtain ⟨B,j,_⟩ := q _ m
      exact ⟨B,fun _ => j⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose P e using y
  exact ⟨P,e⟩

theorem same_event (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) (d : NullMeasurableSet B μ) :
    P A = P B ↔ A =ᵐ[μ] B := by
  constructor
  · intro h
    have e := p A a
    rw [h] at e
    filter_upwards [e.symm.trans (p B d)] with x k
    change (x ∈ A) = (x ∈ B)
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha,hb] at k ⊢
  · intro h
    apply unique_op s b r
    filter_upwards [p A a,p B d,h] with x u v w
    change (x ∈ A) = (x ∈ B) at w
    rw [u,v]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha,hb] at w ⊢

theorem event_at (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) :
    star (P A) = P A ∧ P A * P A = P A := by
  constructor
  · apply unique_op s b r
    rw [map_star]
    filter_upwards [p _ a] with x e
    rw [ContinuousMap.star_apply,e]
    by_cases k : x ∈ A <;> simp [k]
  · apply unique_op s b r
    rw [map_mul]
    filter_upwards [p _ a] with x e
    rw [ContinuousMap.mul_apply,e]
    by_cases k : x ∈ A <;> simp [k]

#print axioms SectorLInfinity.family
#print axioms SectorLInfinity.same_event
#print axioms SectorLInfinity.event_at
end SectorLInfinity
