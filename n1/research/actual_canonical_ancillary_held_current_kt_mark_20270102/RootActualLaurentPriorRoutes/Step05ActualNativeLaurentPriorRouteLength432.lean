import Step05ActualNativeLaurentCoupledWeighted432
import Step05ActualNativeOriginalDirectChildRebound432
import Step05ActualNativePriorBankDerivativeRadial432

/-! Actual original universal link cover -> coupled curvature bank
weighted summability. Literal numbered axes/colors, actual canonical
integer relative routes and original C3/C4 coupled Laurent lifts;
no finite mesh fit or arbitrary bank callback. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def rawTopNativeLaurentCoordEquiv432(k:ℕ):(Fin k→LiftVector)≃ActualStationaryLaurentExponent432 k where
  toFun z q:=z q.1 q.2
  invFun n i μ:=n (i,μ)
  left_inv _:=rfl
  right_inv _:=rfl

theorem rawTopNativeActualC3RouteLengthLaurent432(z:Fin 2→LiftVector):
    rawTopActualC3RouteLength432 z=rawTopNativeLaurentLength432 (rawTopNativeLaurentCoordEquiv432 2 z):=by
  unfold rawTopActualC3RouteLength432 rawTopDirectC3Route432 rawTopNativeLaurentLength432
  simp [canonicalRoute_length,rawTopNativeLaurentCoordEquiv432,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem rawTopNativeActualC4RouteLengthLaurent432(z:Fin 3→LiftVector):
    rawTopActualC4RouteLength432 z=rawTopNativeLaurentLength432 (rawTopNativeLaurentCoordEquiv432 3 z):=by
  unfold rawTopActualC4RouteLength432 rawTopDirectC4Route432 rawTopNativeLaurentLength432
  simp [canonicalRoute_length,rawTopNativeLaurentCoordEquiv432,Fintype.sum_prod_type,Fin.sum_univ_succ,add_assoc]


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3RouteLengthLaurent432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4RouteLengthLaurent432
