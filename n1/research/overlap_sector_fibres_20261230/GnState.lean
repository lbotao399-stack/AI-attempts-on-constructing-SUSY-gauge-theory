import GnStar
import GnNegative
import GnInsert

/-!
# Every point gives a positive normalized polynomial state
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

theorem square (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (s : Seed T) (b : AlgebraOf T S)
    (p : Projection T E) {L : localPoly T →ₗ[ℂ] S}
    (l : ∀ A : localPoly T, SectorLimit.LiftFor T E A.val (L A).val)
    {A D Y : localPoly T} (i : Adj T A D) (e : Y.val = D.val * A.val) (x : X) :
    (g (L Y) x).im = 0 ∧ 0 ≤ (g (L Y) x).re := by
  have k := (adjoint s p l (square_self i e)).symm
  refine nonnegative g s b (L Y) k ?_ x
  intro f q
  rw [coefficient s b p i e (l Y)]
  exact positive_inverse g f q _

theorem states : StateClaim := by
  intro T X t S g s a b E p
  obtain ⟨L,l⟩ := lifted_map s a b p
  let F := (g : S →⋆ₐ[ℂ] C(X,ℂ)).toAlgHom.toLinearMap.comp L
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro A Z z
    exact congrArg g (Subtype.ext (SectorLimit.lift_only s (l A) z))
  · intro x
    refine ⟨?_,?_,?_⟩
    · intro J j
      change g (L J) x = 1
      rw [unital s b p l j,map_one]
      rfl
    · intro A D i
      change g (L D) x = conj (g (L A) x)
      rw [adjoint s p l i,map_star]
      rfl
    · intro A D Y i e
      exact square g s b p l i e x
  · intro H h
    exact LinearMap.ext (fun A => h.1 A (L A) (l A))

#print axioms SectorGNS.square
#print axioms SectorGNS.states
end SectorGNS
