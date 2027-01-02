/- Insert in ActualExplicitCanonicalLocalFiberJan02 immediately
after actualExplicitCanonicalLocalAbsoluteEqJan02, before section
end. Exact original actual selected local dependent assignment. -/
theorem actualExplicitCanonicalLocalAbsoluteMemJan02(u):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP
      (actualExplicitCanonicalLocalAssignmentJan02 W A C d labels hRestrict hRaw hSend) u∈labels:=by
  obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey u)).mp ⟨u,rfl⟩
  obtain ⟨i,hi⟩:=hRestrict l hl
  have hu:GKey (e u)=LKey u:=congrFun
    (congrArg DFunLike.coe (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw)) u
  have hi':i=e u:=GKey.injective ((congrArg Sigma.fst hi).trans (he.trans hu.symm))
  subst i
  rw [actualExplicitCanonicalLocalAbsoluteEqJan02 W A C d labels hRestrict hRaw hSend u,hi]
  exact hl
