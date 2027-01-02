import ActualOldNativePhysicalPrimitiveEndpoints432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeBareProjectionEndpoint432(cut:NativeSite n)(U:Config n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeBareInitialCutColorProjectionBank432 cut U rm 1 a)
      (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1):=by
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  apply ActualOldNativePathEndpointMod432.scale
  apply ActualOldNativePathEndpointMod432.add (ActualOldNativePathEndpointMod432.one _)
  apply ActualOldNativePathEndpointMod432.scale
  apply ActualOldNativePathEndpointMod432.mul (actualOldNativeBareBlockEndpoint432 _ _ _ _)
  apply ActualOldNativePathEndpointMod432.series
  intro j
  apply ActualOldNativePathEndpointMod432.series
  intro r
  split
  · exact ((actualOldNativeBareBlockEndpoint432 _ _ _ _).pow j).mul ((actualOldNativeBareBlockEndpoint432 _ _ _ _).pow r)
  · intro i j p
    exact Empty.elim p
theorem actualOldNativeBandProjectionEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeBandProjection432 F U cut η K rm L a)
      (fun i=>toNativeSite (fineCenter L hL hn i.1)) (fun j=>toNativeSite (fineCenter L hL hn j.1)):=by
  unfold actualOldNativeBandProjection432
  apply ActualOldNativePathEndpointMod432.scale
  apply ActualOldNativePathEndpointMod432.add (ActualOldNativePathEndpointMod432.one _)
  apply ActualOldNativePathEndpointMod432.mul (actualOldNativeBandTransportEndpoint432 L hL hn F U cut rm a)
  apply ActualOldNativePathEndpointMod432.series
  intro k
  exact (actualOldNativeBandErrorEndpoint432 L hL hn F U cut η K rm a).pow k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionEndpoint432
