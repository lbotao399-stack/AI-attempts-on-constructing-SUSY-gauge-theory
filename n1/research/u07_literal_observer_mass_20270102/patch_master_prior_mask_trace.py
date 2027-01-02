from pathlib import Path
import sys
p=Path(sys.argv[1]); t=Path(sys.argv[2]); s=p.read_text(); q=t.read_text()
def repl(src,a,b):
    assert src.count(a)==1,(src.count(a),a[:180])
    return src.replace(a,b)
q=repl(q,'    (Independent:Key→Type) where\n','    (Independent:Key→Type)(MaskQuery:Type) where\n')
q=repl(q,'  guard:Guard\n','  guard:Guard\n  maskQuery:MaskQuery\n')
s=repl(s,'''  IndependentSource
/-- Full local original key source identity''','''  IndependentSource (Finset (NativeSite M.val)×Finset (Link N.val))
/-- Full local original key source identity''')
s=repl(s,'''  exact ⟨⟨k,l k⟩,prior,regions,assignment,Evariant,DefaultRep,guard⟩''','''  let maskQuery:=MasterPriorMaskQuery l (Marks p) cs j a b d bs k
  exact ⟨⟨k,l k⟩,prior,regions,assignment,Evariant,DefaultRep,guard,maskQuery⟩''')
s=repl(s,'''  guard:ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)
  read:List Read''','''  guard:ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)
  priorMaskQuery:Finset (NativeSite M.val)×Finset (Link N.val)
  read:List Read''')
s=repl(s,'''  guard:=k.source.guard
  read:=k.read''','''  guard:=k.source.guard
  priorMaskQuery:=k.source.maskQuery
  read:=k.read''')
s=repl(s,'''  actualOldCurrentReadPacketUnion432 P {z:=globalBaseZSource k}

/-- Reordered packet union''','''  actualOldCurrentReadPacketUnion432
    (actualOldCurrentReadPacketUnion432 P {z:=globalBaseZSource k})
    (actualIntrinsicPriorQueryPacketJan02 (I:=Act) C.gaugeStep tr.maskQuery.1 tr.maskQuery.2)

/-- Reordered packet union''')
start=s.index('theorem actualExplicitMasterTracePriorSupportLocalEqJan02')
end=s.index('/-- Every original canonical input slot',start)
old=s[start:end]
new=repl(old,'''  classical
  unfold actualExplicitGlobalPriorRemoteSupportJan02''','''  classical
  have hMask:MasterPriorMaskSupport p.1.1 (Marks p) (gcs p) (gj p) (ga p) (gc p) (gd p) (gbs p) k=
      MasterPriorMaskSupport p'.1.1 (Marks p') (gcs p') (gj p') (ga p') (gc p') (gd p') (gbs p') k:=by
    have hh:=congrArg ActualExplicitOwnerSelectionTraceJan02.maskQuery ht
    exact congrArg (fun Q:Finset (NativeSite M.val)×Finset (Link N.val)=>
      actualIntrinsicPriorQuerySupportJan02 C.gaugeStep Xseed Q.1 Q.2) hh
  unfold actualExplicitGlobalPriorRemoteSupportJan02''')
new=repl(new,'''  cases role with
  | none=>rfl''','''  simp only [h] at hMask
  cases role with
  | none=>simpa using hMask''')
new=repl(new,'''      exact congrArg₂ Finset.union
        (actualExplicitMasterOwnRemoteQueryEqJan02 e _ _ _ _ hs hshort hrect hRaw)
        (actualExplicitMasterOwnRemoteQueryEqJan02 e _ _ _ _ hs hshort hrect hOrbit)
    | inr other=>
      cases other <;> rfl''','''      exact congrArg₂ Finset.union
        (congrArg₂ Finset.union
          (actualExplicitMasterOwnRemoteQueryEqJan02 e _ _ _ _ hs hshort hrect hRaw) hMask)
        (actualExplicitMasterOwnRemoteQueryEqJan02 e _ _ _ _ hs hshort hrect hOrbit)
    | inr other=>
      cases other <;> exact congrArg (fun Q=>_∪Q) hMask''')
s=s[:start]+new+s[end:]
p.write_text(s);t.write_text(q)
