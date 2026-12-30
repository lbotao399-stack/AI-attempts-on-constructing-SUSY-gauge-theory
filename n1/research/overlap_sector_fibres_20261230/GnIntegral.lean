import GnSections

/-!
# The vacuum orbit has exactly its original norm after integration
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

variable [MeasurableSpace X] {μ : Measure X}
variable {F : localPoly T →ₗ[ℂ] C(X,ℂ)} {Q : X → Fiber T}

theorem diagonal (Q : Fiber T) (A : localPoly T) :
    pair Q A A = ((size Q A ^ 2 : ℝ) : ℂ) := by
  letI := Q.normed
  letI := Q.inner
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Q.read A)

theorem sections (s : Seed T) (a : Graded T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Projection T E) (h : Coordinates T E g F) (k : ∀ x, Cyclic T (atPoint F x) (Q x)) :
    Sections T g μ Q := by
  have w := weighted s a b r p h k
  have j (A B : localPoly T) : ∫ x, pair (Q x) A B ∂μ =
      ⟪(A.val T.Ω : T.H),(B.val T.Ω : T.H)⟫_ℂ := by
    have z := w A B 1
    simp only [map_one,ContinuousMap.one_apply,one_mul] at z
    exact z
  refine ⟨(basics s k).1,(basics s k).2,j,?_,?_⟩
  · intro A
    have z := j A A
    simp only [SectorGNS.diagonal,integral_complex_ofReal,inner_self_eq_norm_sq_to_K] at z
    apply Complex.ofReal_injective
    rw [z,Complex.ofReal_pow]
    rfl
  · intro A B Y Z
    have z := w A B (star Y * Z)
    rw [map_mul,map_star] at z
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact z

#print axioms SectorGNS.diagonal
#print axioms SectorGNS.sections
end SectorGNS
