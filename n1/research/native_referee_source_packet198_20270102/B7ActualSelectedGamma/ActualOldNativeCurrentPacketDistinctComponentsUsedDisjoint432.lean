import ActualOldNativeCurrentPacketDistinctComponentsCovZero432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key:Type}
  [Fintype I][DecidableEq I][DecidableEq Key]
variable (w:Windows I (Link n×Fin 3))
variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
variable (P:Key→ActualOldCurrentReadPacket432 n m I)
variable (tokens:Key→List (ActualOldPhysicalRead432 n m))(base D:Key→ActualOrdinaryDecoratedRead n m)
variable (Gamma Delta:Finset Key)

theorem actualOldNativeCurrentPacketDistinctComponentsUsedDisjoint432
    (hSupport:∀ k,ordinaryOutputCompleteSupport L
        (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC (tokens k) (P k) (base k))⊆
      ordinaryOutputCompleteSupport L (D k))
    (hSep:∀ k∈Gamma,∀ l∈Delta,
      (actualOrdinaryProjectedComponents D L).connectedComponentMk k ≠
      (actualOrdinaryProjectedComponents D L).connectedComponentMk l):
    Disjoint
      (actualOldNativeCurrentPacketUsedUnion432 w Gamma
        (fun k=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k)))
      (actualOldNativeCurrentPacketUsedUnion432 w Delta
        (fun k=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k))) :=by
  classical
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨k,hk,hk'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Gamma P L F CF CC tokens base i hi (w.loc i) (w.center i)
  obtain ⟨l,hl,hl'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Delta P L F CF CC tokens base i hj (w.loc i) (w.center i)
  apply hSep k hk l hl
  by_cases hkl:k=l
  · rw [hkl]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (actualOrdinaryProjectedComponents D L).Adj k l from
        ⟨hkl,fun hd=>(Finset.disjoint_left.mp hd) (hSupport k hk') (hSupport l hl')⟩).reachable
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurrentPacketDistinctComponentsUsedDisjoint432
