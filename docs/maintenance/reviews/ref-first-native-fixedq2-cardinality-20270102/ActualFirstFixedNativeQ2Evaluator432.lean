import ActualFirstCanonicalQ2Evaluator432
import ActualSamePredictorPatchGeometryJan02

/-! Exact chosen-radius evaluator: uses the strictly verified native
parametric geometry, NOT the alternate +1 patch. The original
first raw native patch is radius (J+3)L-1. Both physical Q1,Q2
use this same native patch and actual J-fold draw. -/
noncomputable section
namespace ActualFirstExactQ2Core432
open Step17Source.Occupied.Marked
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def physicalFixedFrame (r:ℕ)(root:Site n):
    FrameRoutes n (ActualFixedPatchSlot r) FrameOrder where
  site x:=endSigned root (canonicalRoute (actualFixedPatchLift r x))
  pair x y o:=orderedRoute o (actualFixedPatchLift r y-actualFixedPatchLift r x)
  weight _:=1/24

theorem physicalFixedFrameWeights (r:ℕ)(root:Site n):
    (∑o:FrameOrder,(physicalFixedFrame r root).weight o)=1:=by
  norm_num [physicalFixedFrame,FrameOrder,Fintype.card_perm,Nat.factorial]

def physicalFixedPredictor (L J:ℕ)(p:ActualFixedPredictorPatchChoice L J)
    (rL rR:Site n)(axis:Fin 4)(A B:ColorCochain n):Lie3×Lie3:=
  let WL:=physicalFixedFrame p.radius rL
  let WR:=physicalFixedFrame p.radius rR
  let rt:=actualFixedPatchRoot p.radius
  let ell1:=fun d:OffsetChoice L J=>
    let x:=p.member d
    connectorOne (rootOne WL A rt x)
      (pathOne A (WL.site x) (List.replicate L (.inl axis)))
      (rootOne WR A rt x)
  let ell2:=fun d:OffsetChoice L J=>
    let x:=p.member d
    connectorTwo (rootOne WL A rt x)
      (pathOne A (WL.site x) (List.replicate L (.inl axis)))
      (rootOne WR A rt x)
      (rootTwo WL A B rt x)
      (pathTwo A B (WL.site x) (List.replicate L (.inl axis)))
      (rootTwo WR A B rt x)
  (∑d:OffsetChoice L J,((1:ℝ)/(L:ℝ)^(4*J)) • ell1 d,
    ∑d:OffsetChoice L J,((1:ℝ)/(L:ℝ)^(4*J)) • ell2 d)

def physicalActualOlderPatch (L J:ℕ)(hL:0<L):ActualFixedPredictorPatchChoice L J:=
  ⟨(J+3)*L-1,actualFixedPatchOlderAdmissible L J hL⟩

def physicalActualFirstPredictor (L J:ℕ)(hL:0<L)(rL rR:Site n)(axis:Fin 4)
    (A B:ColorCochain n):Lie3×Lie3:=
  physicalFixedPredictor L J (physicalActualOlderPatch L J hL) rL rR axis A B

theorem physicalActualFirstMemberLift (L J:ℕ)(hL:0<L)(d:OffsetChoice L J):
    actualFixedPatchLift ((J+3)*L-1)
      ((physicalActualOlderPatch L J hL).member d)=offset L J d:=by
  exact (physicalActualOlderPatch L J hL).memberLift d

theorem physicalActualFirstCard (L J:ℕ):
    Fintype.card (ActualFixedPatchSlot ((J+3)*L-1))=(2*((J+3)*L-1)+1)^4:=
  actualFixedPatchFullCard _

end ActualFirstExactQ2Core432
#print axioms ActualFirstExactQ2Core432.physicalFixedFrameWeights
#print axioms ActualFirstExactQ2Core432.physicalActualFirstMemberLift
#print axioms ActualFirstExactQ2Core432.physicalActualFirstCard
