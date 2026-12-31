import ActualNonlinearSameRootTreeGauge432
import ActualOrdinaryClassicalChildRecord432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable {M:ℕ+}

/-- Physical lifted path endpoint composition, with literal
positive/negative step transport on the actual stored lattice. -/
theorem actualWardPathEndAppend432 (x:Paper.Lattice M)(p q:List Step):
    actualOccupiedPaperRouteEnd x (p++q)=
      actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp [actualOccupiedPaperRouteEnd,ih]

/-- Actual reverse signed path returns to the same base;
not a claim about shortest torus representatives. -/
theorem actualWardReversePathEnd432 (x:Paper.Lattice M)(p:List Step):
    actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p)
      (actualStationaryReverseRoute p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualStationaryReverseRoute,List.reverse_cons,List.map_append,
      List.map_singleton,actualOccupiedPaperRouteEnd,actualWardPathEndAppend432]
    rw [show p.reverse.map actualStationaryInvertStep =
      actualStationaryReverseRoute p from rfl,ih]
    rcases s with i|i <;>
      simp [actualStationaryInvertStep,actualOccupiedPaperRouteEnd,
        actualOccupiedPaperEnd]

/-- Every actual positive face loop is closed at its own physical
base, even at a periodic boundary. -/
theorem actualWardPositiveFaceClosed432 (x:Paper.Lattice M)(i j:Fin 4):
    actualOccupiedPaperRouteEnd x [.inl i,.inl j,.inr i,.inr j]=x:=by
  simp [actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd] <;> abel

/-- Actual based transported face loop closes at its original
COMMON ROOT, including the true prefix and reverse prefix. -/
theorem actualWardBasedFaceClosed432 (x:Paper.Lattice M)
    (prefix:List Step)(i j:Fin 4)(s:ℤ):
    actualOccupiedPaperRouteEnd x
      (actualStationaryBasedRoute M.val ⟨prefix,.face i j,s⟩)=x:=by
  unfold actualStationaryBasedRoute actualStationaryLoopRoute
  rw [actualWardPathEndAppend432,actualWardPathEndAppend432,
    actualWardPositiveFaceClosed432,actualWardReversePathEnd432]

/-- Exact physical gauge covariance for the actual based curvature
holonomy in the C3/C4 record. Its sign/color read and invariant
tensor contraction are subsequent steps. -/
theorem actualWardBasedFaceHolonomyGauge432
    (g:Paper.Lattice M→Paper.SU2)(U:Paper.GaugeField M)
    (x:Paper.Lattice M)(prefix:List Step)(i j:Fin 4)(s:ℤ):
    actualOccupiedPaperTransport (actualPaperGaugeAction432 g U) x
        (actualStationaryBasedRoute M.val ⟨prefix,.face i j,s⟩)=
      g x*actualOccupiedPaperTransport U x
        (actualStationaryBasedRoute M.val ⟨prefix,.face i j,s⟩)*(g x)⁻¹:=by
  rw [actualPaperTransportGauge432,actualWardBasedFaceClosed432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWardReversePathEnd432
#print axioms Step17Source.Occupied.Marked.actualWardBasedFaceClosed432
#print axioms Step17Source.Occupied.Marked.actualWardBasedFaceHolonomyGauge432
