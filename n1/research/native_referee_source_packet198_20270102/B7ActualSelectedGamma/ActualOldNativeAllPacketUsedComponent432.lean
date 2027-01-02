import ActualOldNativeCurrentPacketDistinctComponentsUsedDisjoint432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)

def actualOldNativeAllPacketUsed432:Finset I:=
  actualOldNativeCurrentPacketUsedUnion432 w Finset.univ P

theorem actualOldNativeAllPacketUsedMember432(i:actualOldNativeAllPacketUsed432 w P):
    ∃k:Key,i.val∈actualOldComponentCoordinates432 w (P k).raw (P k).z:=by
  have hi : i.val ∈ actualOldNativeCurrentPacketUsedUnion432 w Finset.univ P := i.property
  have hj := Eq.mp (congrArg (fun S:Finset I=>i.val∈S)
    (actualOldNativeCurrentPacketUsedUnionEq432 w Finset.univ P)) hi
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hj
  exact ⟨k,hk⟩

def actualOldNativeAllPacketUsedKey432(i:actualOldNativeAllPacketUsed432 w P):Key:=
  Classical.choose (actualOldNativeAllPacketUsedMember432 w P i)

theorem actualOldNativeAllPacketUsedKeyMem432(i:actualOldNativeAllPacketUsed432 w P):
    i.val∈actualOldComponentCoordinates432 w
      (P (actualOldNativeAllPacketUsedKey432 w P i)).raw
      (P (actualOldNativeAllPacketUsedKey432 w P i)).z:=
  Classical.choose_spec (actualOldNativeAllPacketUsedMember432 w P i)

variable (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
def actualOldNativeAllPacketUsedComponent432(i:actualOldNativeAllPacketUsed432 w P):
    (actualOrdinaryProjectedComponents D L).ConnectedComponent:=
  (actualOrdinaryProjectedComponents D L).connectedComponentMk
    (actualOldNativeAllPacketUsedKey432 w P i)

theorem actualOldNativeAllPacketUsedComponentExact432
    (hW:∀ k i,i∈actualOldComponentCoordinates432 w (P k).raw (P k).z→
      ∀q∈w.patch i,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (D k))
    (i:actualOldNativeAllPacketUsed432 w P)(k:Key)
    (hk:i.val∈actualOldComponentCoordinates432 w (P k).raw (P k).z):
    actualOldNativeAllPacketUsedComponent432 w P L D i=
      (actualOrdinaryProjectedComponents D L).connectedComponentMk k:=by
  let j:=actualOldNativeAllPacketUsedKey432 w P i
  have hj:=actualOldNativeAllPacketUsedKeyMem432 w P i
  have h1:=hW j i.val hj (w.loc i.val) (w.center i.val)
  have h2:=hW k i.val hk (w.loc i.val) (w.center i.val)
  change (actualOrdinaryProjectedComponents D L).connectedComponentMk j=_
  by_cases h:j=k
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (actualOrdinaryProjectedComponents D L).Adj j k from
        ⟨h,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩).reachable

theorem actualOldNativeAllPacketUsedCovNoCross432 (A:Rows (Link n×Fin 3) R)
    (hW:∀ k i,i∈actualOldComponentCoordinates432 w (P k).raw (P k).z→
      ∀q∈w.patch i,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (D k))
    (i j:actualOldNativeAllPacketUsed432 w P)
    (hne:actualOldNativeAllPacketUsedComponent432 w P L D i≠
      actualOldNativeAllPacketUsedComponent432 w P L D j):
    (w.cov A).submatrix (fun k:actualOldNativeAllPacketUsed432 w P=>k.val)
      (fun k:actualOldNativeAllPacketUsed432 w P=>k.val) i j=0:=by
  let k:=actualOldNativeAllPacketUsedKey432 w P i
  let l:=actualOldNativeAllPacketUsedKey432 w P j
  have hk:=actualOldNativeAllPacketUsedKeyMem432 w P i
  have hl:=actualOldNativeAllPacketUsedKeyMem432 w P j
  have hd:Disjoint (ordinaryOutputCompleteSupport L (D k)) (ordinaryOutputCompleteSupport L (D l)):=by
    by_contra h
    have hkl:k≠l:=by
      intro he
      apply hne
      change (actualOrdinaryProjectedComponents D L).connectedComponentMk k=
        (actualOrdinaryProjectedComponents D L).connectedComponentMk l
      rw [he]
    apply hne
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (actualOrdinaryProjectedComponents D L).Adj k l from ⟨hkl,h⟩).reachable
  have hij:w.loc j.val∉w.patch i.val:=by
    intro h
    exact (Finset.disjoint_left.mp hd) (hW k i.val hk _ h) (hW l j.val hl _ (w.center j.val))
  have hji:w.loc i.val∉w.patch j.val:=by
    intro h
    exact (Finset.disjoint_left.mp hd) (hW k i.val hk _ (w.center i.val)) (hW l j.val hl _ h)
  simp [Matrix.submatrix,Windows.cov,Windows.entry,hij,hji]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllPacketUsedComponentExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllPacketUsedCovNoCross432
