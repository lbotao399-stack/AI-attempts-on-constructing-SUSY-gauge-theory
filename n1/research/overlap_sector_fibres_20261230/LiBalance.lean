import LiEvent

/-!
# The probability of an event is its vacuum expectation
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

theorem mass (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) :
    ⟪(T.Ω : T.H),(P A).val T.Ω⟫_ℂ = (μ.real A : ℂ) := by
  have d := measurableSet_toMeasurable μ A
  have k := (same_event s b r p d.nullMeasurableSet a).mpr a.toMeasurable_ae_eq
  rw [← k,← r.2.2,integral_congr_ae (p _ d.nullMeasurableSet),
    integral_indicator_const _ d,Complex.real_smul,mul_one,measureReal_congr a.toMeasurable_ae_eq]

theorem dominates (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) (D : S) :
    P A * D = P A ↔ ∀ᵐ x ∂μ, x ∈ A → g D x = 1 := by
  constructor
  · intro e
    have k := congrArg g e
    rw [map_mul] at k
    filter_upwards [p _ a] with x h i
    have u := ContinuousMap.congr_fun k x
    rw [ContinuousMap.mul_apply,h,Set.indicator_of_mem i,one_mul] at u
    exact u
  · intro h
    apply unique_op s b r
    rw [map_mul]
    filter_upwards [p _ a,h] with x e y
    rw [ContinuousMap.mul_apply,e]
    by_cases i : x ∈ A
    · rw [y i,mul_one]
    · simp [i]

theorem join (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (A : ℕ → Set X) (a : ∀ n, NullMeasurableSet (A n) μ) (D : S) :
    P (⋃ n, A n) * D = P (⋃ n, A n) ↔ ∀ n, P (A n) * D = P (A n) := by
  rw [dominates s b r p (.iUnion a)]
  constructor
  · intro h n
    apply (dominates s b r p (a n) D).mpr
    filter_upwards [h] with x v y
    exact v (Set.mem_iUnion.mpr ⟨n,y⟩)
  · intro h
    have e := ae_all_iff.mpr (fun n => (dominates s b r p (a n) D).mp (h n))
    filter_upwards [e] with x v y
    obtain ⟨n,i⟩ := Set.mem_iUnion.mp y
    exact v n i

#print axioms SectorLInfinity.mass
#print axioms SectorLInfinity.dominates
#print axioms SectorLInfinity.join
end SectorLInfinity
