import ActualPaperNativeMixedCanonicalCrossingCount432
import ActualPaperNativeReplicaCrossingChord432

/-! Actual stored-link OCCURRENCE list (repetitions retained) is counted
by straight lower read indices. Only the index range is converted to
a finite set, never the physical stored-link list. This binds the
before-L canonical crossing count to the actual copied word price. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaStraight851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualPaperPositiveAxisReads432(x:Site n)(j:Fin 4)(a:ℕ):
    actualRouteReads x (List.replicate a (.inl j))=
      (List.range a).map (fun k=>(straightEnd x j k,j)):=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    rw [List.replicate_succ',routeReads_append,List.range_succ,List.map_append,ih]
    rfl

theorem actualPaperNegativeAxisReads432(x:Site n)(j:Fin 4)(a:ℕ):
    actualRouteReads x (List.replicate a (.inr j))=
      (List.range a).map (fun k=>(retreat (actualPaperNegativeAxisEnd432 x j k) j,j)):=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    rw [List.replicate_succ',routeReads_append,List.range_succ,List.map_append,ih]
    rfl

private theorem actualPaperCountRangeFilter432(a:ℕ)(p:ℕ→Bool):
    (List.range a).countP p=((Finset.range a).filter (fun k=>p k=true)).card:=by
  classical
  rw [List.countP_eq_length_filter]
  rw [←List.toFinset_card_of_nodup (List.Nodup.filter p List.nodup_range)]
  congr 1
  ext k
  simp [List.mem_range]

theorem actualPaperReplicaAxisReadCount432
    (L:ℕ)(x:Site n)(j:Fin 4)(d:ℤ):
    actualPaperReplicaPathCrossingReads432 L x (axisRoute j d)=
      actualPaperSignedAxisCrossingCount432 L x j d:=by
  classical
  unfold axisRoute actualPaperSignedAxisCrossingCount432 actualPaperReplicaPathCrossingReads432
  by_cases hd:d<0
  · simp only [hd,if_true]
    rw [actualPaperNegativeAxisReads432,List.countP_map,actualPaperCountRangeFilter432]
    simp [actualPaperNegativeAxisCrossings432,Function.comp_def]
  · simp only [hd,if_false]
    rw [actualPaperPositiveAxisReads432,List.countP_map,actualPaperCountRangeFilter432]
    simp [actualPaperPositiveAxisCrossings432,Function.comp_def]

theorem actualPaperReplicaMixedCanonicalReadCount432
    (L:ℕ)(x:Site n)(r z:LiftVector):
    actualPaperReplicaPathCrossingReads432 L x (canonicalRoute (registeredMixedDisplacement L r z))=
      actualPaperMixedCanonicalCrossingCount432 L x r z:=by
  unfold actualPaperMixedCanonicalCrossingCount432 canonicalRoute
  -- Count the concatenated occurrence lists at the true successive starts.
  unfold actualPaperReplicaPathCrossingReads432
  simp only [routeReads_append,List.countP_append,endSigned_append,←Nat.add_assoc]
  change actualPaperReplicaPathCrossingReads432 L x (axisRoute 0 ((registeredMixedDisplacement L r z) 0))+
    actualPaperReplicaPathCrossingReads432 L (endSigned x (axisRoute 0 ((registeredMixedDisplacement L r z) 0))) (axisRoute 1 ((registeredMixedDisplacement L r z) 1))+
    actualPaperReplicaPathCrossingReads432 L (endSigned (endSigned x (axisRoute 0 ((registeredMixedDisplacement L r z) 0))) (axisRoute 1 ((registeredMixedDisplacement L r z) 1))) (axisRoute 2 ((registeredMixedDisplacement L r z) 2))+
    actualPaperReplicaPathCrossingReads432 L (endSigned (endSigned (endSigned x (axisRoute 0 ((registeredMixedDisplacement L r z) 0))) (axisRoute 1 ((registeredMixedDisplacement L r z) 1))) (axisRoute 2 ((registeredMixedDisplacement L r z) 2))) (axisRoute 3 ((registeredMixedDisplacement L r z) 3))=_
  simp only [actualPaperReplicaAxisReadCount432]

theorem actualPaperPhysicalMixedReplicaCrossingChord432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(V:Config m)(x:Site n)(z:LiftVector)(δ:ℝ)
    (hd:0≤δ)
    (hRead:∀e∈actualRouteReads x (canonicalRoute (registeredMixedDisplacement L
      (actualCenteredMidResidue L (registeredResidue L hL x)) z)),
      crosses L e.1 e.2→chord (V (physicalParent L e.1,e.2))≤δ):
    chord (signedTransport (centeredReplica L V) x (canonicalRoute (registeredMixedDisplacement L
      (actualCenteredMidResidue L (registeredResidue L hL x)) z)))≤
      (((∑i,(z i).natAbs)+4:ℕ):ℝ)*δ:=by
  refine (actualPaperReplicaPathCrossingChord432 L V x _ δ hd hRead).trans ?_
  apply mul_le_mul_of_nonneg_right _ hd
  rw [actualPaperReplicaMixedCanonicalReadCount432]
  exact_mod_cast actualPaperPhysicalMixedCanonicalCrossingCountBound432 L hL hn x z

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperPositiveAxisReads432
#print axioms Step17Source.Occupied.Marked.actualPaperNegativeAxisReads432
#print axioms Step17Source.Occupied.Marked.actualPaperReplicaAxisReadCount432
#print axioms Step17Source.Occupied.Marked.actualPaperReplicaMixedCanonicalReadCount432
#print axioms Step17Source.Occupied.Marked.actualPaperPhysicalMixedReplicaCrossingChord432
