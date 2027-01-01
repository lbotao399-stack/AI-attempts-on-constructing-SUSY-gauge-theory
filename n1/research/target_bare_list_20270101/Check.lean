import TargetBareList.GapProof

example : TargetBareList.AsksNoMore := TargetBareList.asksNoMore
example : TargetBareList.AsksNoLess := TargetBareList.asksNoLess
example : TargetBareList.RootFromBareList := TargetBareList.root
example : TargetBareList.GapAsksNoMore := TargetBareList.gapAsksNoMore
example : TargetBareList.GapFromBareList := TargetBareList.gapRoot
example (K : TargetBareList.References) (h : Nonempty (TargetBareList.BareListInputs K fun _ => True)) : Paper.SuperYangMills :=
  TargetBareList.root K h

#print axioms TargetBareList.asksNoMore
#print axioms TargetBareList.asksNoLess
#print axioms TargetBareList.root
#print axioms TargetBareList.gapAsksNoMore
#print axioms TargetBareList.gapRoot
