import GnLift

/-!
# The compression lift preserves the identity and the formal adjoint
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

variable {L : localPoly T →ₗ[ℂ] S}

theorem unital (s : Seed T) (b : AlgebraOf T S) (p : Projection T E)
    (l : ∀ A : localPoly T, SectorLimit.LiftFor T E A.val (L A).val)
    {J : localPoly T} (j : J.val = 1) : L J = 1 := by
  apply equal_on_vacuum s b
  have e : (L J).val T.Ω = (proj T (J.val T.Ω) : T.H) :=
    SectorLimit.lift_action s p (l J) (unit_poly T)
  rw [e,j,Module.End.one_apply,VacuumCorner.self s.vacuum_trans]
  rfl

theorem adjoint (s : Seed T) (p : Projection T E)
    (l : ∀ A : localPoly T, SectorLimit.LiftFor T E A.val (L A).val)
    {A D : localPoly T} (i : Adj T A D) : L D = star (L A) := by
  have d : IsAdj A.val D.val := i
  obtain ⟨z,k,r,h,_⟩ := l A
  obtain ⟨y,_,u,j,_⟩ := l D
  rw [proj_unique p] at r u
  have a : z = compOp d := ContinuousLinearMap.ext (fun v => (r v).trans (comp_apply d v).symm)
  have c : y = compOp d.symm :=
    ContinuousLinearMap.ext (fun v => (u v).trans (comp_apply d.symm v).symm)
  have q := star_lift s k h
  rw [a,comp_star,← c] at q
  exact Subtype.ext (lift_unique s j q)

theorem square_self {A D Y : localPoly T} (i : Adj T A D) (r : Y.val = D.val * A.val) :
    Adj T Y Y := by
  have d : IsAdj A.val D.val := i
  change IsAdj Y.val Y.val
  rw [r]
  exact d.symm.mul d

#print axioms SectorGNS.unital
#print axioms SectorGNS.adjoint
#print axioms SectorGNS.square_self
end SectorGNS
