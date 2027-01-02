import ActualOldNativeGroupedBandPaths432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
def actualOldNativeBandLiftLength432(z:LiftVector):ℕ:=∑i,(z i).natAbs

theorem actualOldNativeBandRouteLength432(p:ActualOldNativeBandPath432):
    (actualOldNativeBandRoute432 p).length=actualOldNativeBandLiftLength432 p.1:=by
  unfold actualOldNativeBandRoute432 actualOrderedLiftRoute actualOldNativeBandLiftLength432
  calc
    _ = ∑i:Fin 4,(p.1 (p.2 i)).natAbs:=by
      simp [List.length_append,axisRoute,Fin.sum_univ_four,add_assoc]
    _ = _:=Equiv.sum_comp p.2 (fun i:Fin 4=>(p.1 i).natAbs)

theorem actualOldNativeBandJoinedLength432(p:ActualOldNativeTwoBandPaths432):
    (actualOldNativeBandJoinedRoute432 p).length=
      actualOldNativeBandLiftLength432 p.1.1+actualOldNativeBandLiftLength432 p.2.1:=by
  simp [actualOldNativeBandJoinedRoute432,actualOldNativeBandRouteLength432]

theorem actualOldNativeBandComparisonLength432(p:ActualOldNativeTwoBandPaths432):
    (actualOldNativeBandComparisonRoute432 p).length≤(actualOldNativeBandJoinedRoute432 p).length:=by
  rw [actualOldNativeBandJoinedLength432]
  unfold actualOldNativeBandComparisonRoute432 actualOldNativeBandTotalLift432 actualOldNativeBandLiftLength432
  rw [canonicalRoute_length,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>Int.natAbs_add_le _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandRouteLength432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandComparisonLength432
