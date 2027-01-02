import ActualOldNativePhysicalContourPathAnchor432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualReplicaPlaquette851
open OriginalActualCompletePathMatrix948
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

/- Literal graph exterior endpoints and scalar trace root of the actual
   chosen physical path labels. Registration preserves all prior tokens;
   the scalar root is not an exterior word generator. -/
def actualOldNativePhysicalPostGraphRegTokens432
    (D:PathMatrix ((NativeSite m×Fin 4)×Fin 3) ((NativeSite m×Fin 4)×Fin 3))
    (reg:ActualPostGraphKey D→List (ActualOldPhysicalRead432 n m))
    (p:ActualPostGraphKey D):List (ActualOldPhysicalRead432 n m):=
  .coarseSite (fromNativeSite p.1.1.1) ::
  .coarseSite (fromNativeSite p.2.1.1.1) :: reg p

theorem actualOldNativePhysicalPostGraphRegAnchor432
    (D:PathMatrix ((NativeSite m×Fin 4)×Fin 3) ((NativeSite m×Fin 4)×Fin 3))
    (reg:ActualPostGraphKey D→List (ActualOldPhysicalRead432 n m))
    (p:ActualPostGraphKey D):
    (.coarseSite (fromNativeSite p.1.1.1):ActualOldPhysicalRead432 n m)∈
      actualOldNativePhysicalPostGraphRegTokens432 D reg p:=by
  simp [actualOldNativePhysicalPostGraphRegTokens432]

theorem actualOldNativePhysicalPostGraphEndpointAnchor432
    (L:ℕ)(g:NativeSite m)
    (D:ActualOrdinaryDecoratedRead n m)(tokens:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(held:Finset (Link m))
    (h:(.coarseSite (fromNativeSite g):ActualOldPhysicalRead432 n m)∈tokens):
    g∈ordinaryOutputCompleteSupport L (actualOldOrdinaryDecorateOwnerRead432 D tokens raw held):=by
  have hx:toNativeSite (fromNativeSite g)=g:=funext (fromNativeSiteCoord g)
  rw [←hx]
  exact actualOldOrdinaryDecorateOwnerCoarseSite432 D tokens raw held L (fromNativeSite g) h

variable {Read:Type}
variable (raw flat:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read)
variable (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
variable (L:ℕ)(lo hi:ℝ)(keep:Finset (ActualOldNativePhysicalContourRootKey432 raw))
def actualOldNativePhysicalPostScalarRegTokens432
    (reg:ActualClosedScalarKey (actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep)→
      List (ActualOldPhysicalRead432 n m))
    (p:ActualClosedScalarKey (actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep)):
    List (ActualOldPhysicalRead432 n m):=
  actualOldNativeCompressionRootToken432 p.2.val.val.1 :: reg p

theorem actualOldNativePhysicalPostScalarRegRoot432
    (reg:ActualClosedScalarKey (actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep)→
      List (ActualOldPhysicalRead432 n m))
    (p:ActualClosedScalarKey (actualOldNativePhysicalContourFiniteBank432 raw flat matchPath L lo hi keep)):
    actualOldNativeCompressionRootToken432 p.2.val.val.1∈
      actualOldNativePhysicalPostScalarRegTokens432 raw flat matchPath L lo hi keep reg p:=by
  simp [actualOldNativePhysicalPostScalarRegTokens432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPostGraphRegAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPostGraphEndpointAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPostScalarRegRoot432
