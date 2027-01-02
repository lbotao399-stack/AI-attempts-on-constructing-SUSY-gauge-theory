import ActualFirstNativeResolvedHeldBankReadEq432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}

theorem actualFirstNativeResolvedHeldBankReadOfShapeForAllKeep432
    (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))
    (x y:Z)(agree:Read→Prop)(e:ActualFirstNativePrimitiveReadAgreement432 (Wt x) (Wt y) agree)
    (hxy:ActualOldNativePrimitiveShape432 (Wt x) (Wt y))
    (he:e.fixedShape=hxy)(hc:ActualFirstNativePrimitiveShapeComp432 (h x) hxy (h y)):
    ∀keep:ActualOldNativePrimitiveKeep432 W, ActualFirstNativeResolvedHeldBankReadEq432 (actualOldNativeResolvedHeldFixedWick432 W Wt h keep)
      (actualOldNativeResolvedHeldFixedReads432 W Wt h keep) x y agree:=by
  intro keep
  subst hxy
  exact actualFirstNativeResolvedHeldBankReadEq432 W Wt h keep x y agree e hc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeResolvedHeldBankReadOfShapeForAllKeep432
