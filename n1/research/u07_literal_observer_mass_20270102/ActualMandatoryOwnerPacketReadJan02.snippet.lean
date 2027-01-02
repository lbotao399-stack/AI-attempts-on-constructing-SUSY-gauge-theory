/- Insert in ActualExplicitGaugeMasterReadsJan02, immediately after
actualExplicitMasterMandatoryOwnerReadPacketJan02 (same section
Mandatory, existing Packet/Mand/Own/Core/FullMandatory notation).
Source-only exact read inclusion, no new read/measure. -/

/-- The literal existing numeric query before its own-window closure. -/
def actualExplicitMasterMandatoryQueryCoreJan02(l:Mand):Packet:=MandatoryCore l

/-- The literal existing mandatory query after the original column
and flat determinant structural closure; no altered enumeration. -/
def actualExplicitMasterMandatoryQueryReadJan02(l:Mand):Packet:=FullMandatory l

theorem actualExplicitMandatoryPacketFoldContainsJan02
    {T:Type}(p:T→Packet)(ls:List T)(P:Packet):
    let O:=ls.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc (p q)) P
    (P.raw⊆O.raw ∧ P.z⊆O.z ∧ P.held⊆O.held) ∧
    ∀q∈ls,(p q).raw⊆O.raw ∧ (p q).z⊆O.z ∧ (p q).held⊆O.held:=by
  induction ls generalizing P with
  | nil =>
    exact ⟨⟨Finset.Subset.rfl,Finset.Subset.rfl,Finset.Subset.rfl⟩,by simp⟩
  | cons j js ih =>
    dsimp only [List.foldl_cons]
    let P':=actualOldCurrentReadPacketUnion432 P (p j)
    have H:=ih P'
    refine ⟨⟨Finset.subset_union_left.trans H.1.1,
      Finset.subset_union_left.trans H.1.2.1,
      Finset.subset_union_left.trans H.1.2.2⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he|he
    · subst q
      exact ⟨Finset.subset_union_right.trans H.1.1,
        Finset.subset_union_right.trans H.1.2.1,
        Finset.subset_union_right.trans H.1.2.2⟩
    · exact H.2 q he

/-- Mandatory Core's true raw, z, held fields survive the actual
columns and flat determinant structural union. -/
theorem actualExplicitMasterMandatoryCoreInQueryJan02(l:Mand):
    (MandatoryCore l).raw⊆(FullMandatory l).raw ∧
    (MandatoryCore l).z⊆(FullMandatory l).z ∧
    (MandatoryCore l).held⊆(FullMandatory l).held:=by
  let P:=actualOldCurrentReadPacketUnion432 (mandatoryExtra l) (MandatoryCore l)
  let C0:=P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P
  have H: (MandatoryCore l).raw⊆C0.raw ∧
      (MandatoryCore l).z⊆C0.z ∧ (MandatoryCore l).held⊆C0.held:=by
    have h:=(actualExplicitMandatoryPacketFoldContainsJan02 columnSource P.columns.toList P).1
    exact ⟨Finset.subset_union_right.trans h.1,
      Finset.subset_union_right.trans h.2.1,Finset.subset_union_right.trans h.2.2⟩
  rcases l with e|d|tag|pr
  · exact H
  · exact ⟨H.1.trans Finset.subset_union_left,H.2.1.trans Finset.subset_union_left,
      H.2.2.trans Finset.subset_union_left⟩
  · exact H
  · exact H

theorem actualExplicitMasterMandatoryQueryInOwnerJan02(o:Own)(q:Mand)
    (hq:q∈originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o):
    (MandatoryCore q).raw⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).raw ∧
    (MandatoryCore q).z⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).z ∧
    (MandatoryCore q).held⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).held:=by
  classical
  let qs:=originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o
  let fs:=originalFullFrozenFor851 OG.sites OG.r OG.frozen OG.fsite o
  have h0:=(actualExplicitMandatoryPacketFoldContainsJan02 FullMandatory qs.toList
    ({raw:=fs}:Packet)).2 q (Finset.mem_toList.mpr hq)
  have h1:=actualExplicitMasterMandatoryCoreInQueryJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) q
  exact ⟨h1.1.trans h0.1,h1.2.1.trans h0.2.1,h1.2.2.trans h0.2.2⟩
