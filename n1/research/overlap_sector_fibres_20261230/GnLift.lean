import GnClaim
import SzLift
import DmPoly

/-!
# Make the unique lifted compression into a linear map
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

theorem in_algebra (s : Seed T) (a : Graded T) (b : AlgebraOf T S)
    (p : Projection T E) (A : localPoly T) : ∃ Z : S, SectorLimit.LiftFor T E A.val Z.val := by
  obtain ⟨Z,z,k,r,l,n⟩ := SectorLimit.lift_exists s a p A.2
  exact ⟨⟨Z,(b Z).mpr l.1⟩,z,k,r,l,n⟩

theorem equal_on_vacuum (s : Seed T) (b : AlgebraOf T S) (Y Z : S)
    (u : Y.val T.Ω = Z.val T.Ω) : Y = Z :=
  Subtype.ext (separating s _ _ ((b _).mp Y.2) ((b _).mp Z.2) u)

theorem lifted_map (s : Seed T) (a : Graded T) (b : AlgebraOf T S) (p : Projection T E) :
    ∃ L : localPoly T →ₗ[ℂ] S, ∀ A : localPoly T, SectorLimit.LiftFor T E A.val (L A).val := by
  choose Z z using in_algebra s a b p
  have v (A : localPoly T) : (Z A).val T.Ω = (proj T (A.val T.Ω) : T.H) :=
    SectorLimit.lift_action s p (z A) (unit_poly T)
  refine ⟨{ toFun := Z, map_add' := ?_, map_smul' := ?_ },z⟩
  · intro A B
    apply equal_on_vacuum s b
    change (Z (A+B)).val T.Ω = (Z A).val T.Ω + (Z B).val T.Ω
    rw [v,v,v]
    exact congrArg Subtype.val (plus T (A.val T.Ω) (B.val T.Ω))
  · intro c A
    apply equal_on_vacuum s b
    change (Z (c • A)).val T.Ω = c • (Z A).val T.Ω
    rw [v,v]
    exact congrArg Subtype.val (scale T c (A.val T.Ω))

#print axioms SectorGNS.in_algebra
#print axioms SectorGNS.equal_on_vacuum
#print axioms SectorGNS.lifted_map
end SectorGNS
