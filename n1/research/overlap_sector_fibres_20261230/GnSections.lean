import GnFamilyClaim
import GnInsert
import GsDensity

/-!
# Read off all matrix coefficients from the same continuous functions
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}
variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
variable {X : Type} [TopologicalSpace X] {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {E : T.H → T.U.smooth}

variable {F : localPoly T →ₗ[ℂ] C(X,ℂ)} {Q : X → Fiber T}

theorem pair_value (s : Seed T) (k : ∀ x, Cyclic T (atPoint F x) (Q x))
    (A B : localPoly T) (x : X) : pair (Q x) A B = F (times (rev s A) B) x :=
  (k x).1 A (rev s A) B (times (rev s A) B) (rev_adj s A) rfl

theorem real_pair (Q : Fiber T) (A : localPoly T) :
    (pair Q A A).re = size Q A ^ 2 := by
  letI := Q.normed
  letI := Q.inner
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (Q.read A)

theorem basics (s : Seed T) (k : ∀ x, Cyclic T (atPoint F x) (Q x)) :
    (∀ A B, Continuous (fun x => pair (Q x) A B)) ∧
      (∀ A, Continuous (fun x => size (Q x) A)) := by
  have c (A B : localPoly T) : Continuous (fun x => pair (Q x) A B) := by
    simp only [pair_value s k]
    exact (F _).continuous
  refine ⟨c,fun A => ?_⟩
  have e : (fun x => size (Q x) A) = fun x => Real.sqrt (pair (Q x) A A).re := by
    funext x
    rw [real_pair,Real.sqrt_sq]
    letI := (Q x).normed
    exact norm_nonneg _
  rw [e]
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (c A A))

variable [MeasurableSpace X] {μ : Measure X}

theorem weighted (s : Seed T) (a : Graded T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Projection T E) (h : Coordinates T E g F)
    (k : ∀ x, Cyclic T (atPoint F x) (Q x)) (A B : localPoly T) (C : S) :
    ∫ x, g C x * pair (Q x) A B ∂μ =
      ⟪(A.val T.Ω : T.H),C.val (B.val T.Ω : T.H)⟫_ℂ := by
  obtain ⟨Z,z⟩ := in_algebra s a b p (times (rev s A) B)
  have d := r.2.2 (C * Z)
  rw [map_mul,coefficient s b p (A := A) (D := rev s A) (B := B) (rev_adj s A) rfl z] at d
  simp only [pair_value s k,h _ Z z]
  exact d

#print axioms SectorGNS.pair_value
#print axioms SectorGNS.real_pair
#print axioms SectorGNS.basics
#print axioms SectorGNS.weighted
end SectorGNS
