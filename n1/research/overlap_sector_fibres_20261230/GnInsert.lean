import GnLift
import DmCorner

/-!
# A weighted square is a vacuum matrix element in the original representation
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

theorem coefficient (s : Seed T) (b : AlgebraOf T S) (p : Projection T E)
    {A D B Y : localPoly T} (h : Adj T A D) (e : Y.val = D.val * B.val)
    {Z : S} (z : SectorLimit.LiftFor T E Y.val Z.val) (C : S) :
    ⟪(T.Ω : T.H),(C * Z).val T.Ω⟫_ℂ =
      ⟪(A.val T.Ω : T.H),C.val (B.val T.Ω : T.H)⟫_ℂ := by
  have d : IsAdj A.val D.val := h
  have i := (b _).mp C.2
  have a : Z.val T.Ω = (proj T (Y.val T.Ω) : T.H) :=
    SectorLimit.lift_action s p z (unit_poly T)
  change ⟪(T.Ω : T.H),C.val (Z.val T.Ω)⟫_ℂ = _
  rw [a,entries s i,e]
  exact as_forms s i _ D.2 _ d.symm (B.val T.Ω) ((vector_iff _).mpr ⟨_,B.2,rfl⟩)
    T.Ω (omega_mem T)

#print axioms SectorGNS.coefficient
end SectorGNS
