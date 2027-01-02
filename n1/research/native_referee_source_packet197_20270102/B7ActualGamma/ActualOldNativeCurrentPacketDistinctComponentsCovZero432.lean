import ActualOldNativeCurrentPacketUsedUnion432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
variable (P:Key→ActualOldCurrentReadPacket432 n m I)
variable (tokens:Key→List (ActualOldPhysicalRead432 n m))(base D:Key→ActualOrdinaryDecoratedRead n m)
variable (Gamma Delta:Finset Key)

theorem actualOldNativeCurrentPacketDistinctComponentsCovZero432
    (hSupport:∀ k,ordinaryOutputCompleteSupport L
        (actualOldNativeCurrentPacketCompleteDecorate432 w L F CF CC (tokens k) (P k) (base k))⊆
      ordinaryOutputCompleteSupport L (D k))
    (hSep:∀ k∈Gamma,∀ l∈Delta,
      (actualOrdinaryProjectedComponents D L).connectedComponentMk k ≠
      (actualOrdinaryProjectedComponents D L).connectedComponentMk l)
    (i j:I)
    (hi:i∈actualOldNativeCurrentPacketUsedUnion432 w Gamma
      (fun k=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k)))
    (hj:j∈actualOldNativeCurrentPacketUsedUnion432 w Delta
      (fun k=>actualOldNativeCurrentPacketComplete432 L F CF CC (tokens k) (P k))):
    w.cov A i j=0:=by
  classical
  have hs:∀ k∈Gamma,∀ l∈Delta,
      Disjoint (ordinaryOutputCompleteSupport L (D k)) (ordinaryOutputCompleteSupport L (D l)):=by
    intro k hk l hl
    by_contra hc
    have hkl:k≠l:=by intro h; subst l; exact hSep k hk k hl rfl
    apply hSep k hk l hl
    apply SimpleGraph.ConnectedComponent.eq.mpr
    exact (show (actualOrdinaryProjectedComponents D L).Adj k l from ⟨hkl,hc⟩).reachable
  have hij:w.loc j∉w.patch i:=by
    intro h
    obtain ⟨k,hk,hk'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Gamma P L F CF CC tokens base i hi (w.loc j) h
    obtain ⟨l,hl,hl'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Delta P L F CF CC tokens base j hj (w.loc j) (w.center j)
    exact (Finset.disjoint_left.mp (hs k hk l hl)) (hSupport k hk') (hSupport l hl')
  have hji:w.loc i∉w.patch j:=by
    intro h
    obtain ⟨k,hk,hk'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Gamma P L F CF CC tokens base i hi (w.loc i) (w.center i)
    obtain ⟨l,hl,hl'⟩:=actualOldNativeCurrentPacketUnionWindowSupport432 w Delta P L F CF CC tokens base j hj (w.loc i) h
    exact (Finset.disjoint_left.mp (hs k hk l hl)) (hSupport k hk') (hSupport l hl')
  simp [Windows.cov,Windows.entry,hij,hji]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurrentPacketDistinctComponentsCovZero432
