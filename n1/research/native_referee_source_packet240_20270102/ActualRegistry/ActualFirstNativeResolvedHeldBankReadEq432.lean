import ActualFirstNativeHeldFixedPathReadEq432
import ActualFirstNativePhysicalSharpShapeComp432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedComponentIntegrated851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}
structure ActualFirstNativeResolvedHeldBankReadEq432
    (Bank:ActualOldNativeHeldResolvedWick432 Z n m)
    (R:ActualOldNativeResolvedHeldReads432 Bank Read)(x y:Z)(agree:Read→Prop):Prop where
  plus:ActualFirstNativeHeldPathReadEq432 Bank.plus R.plus x y agree
  J:ActualFirstNativeHeldPathReadEq432 Bank.J R.J x y agree
  minus:ActualFirstNativeHeldPathReadEq432 Bank.minus R.minus x y agree
  P:ActualFirstNativeHeldPathReadEq432 Bank.P R.P x y agree
  Pc:ActualFirstNativeHeldPathReadEq432 Bank.Pc R.Pc x y agree
  M0:ActualFirstNativeHeldPathReadEq432 Bank.M0 R.M0 x y agree
  Mc:ActualFirstNativeHeldPathReadEq432 Bank.Mc R.Mc x y agree
  Ep:ActualFirstNativeHeldPathReadEq432 Bank.Ep R.Ep x y agree
  Eh:ActualFirstNativeHeldPathReadEq432 Bank.Eh R.Eh x y agree
theorem actualFirstNativeResolvedHeldBankReadEq432
    (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))(keep:ActualOldNativePrimitiveKeep432 W)
    (x y:Z)(agree:Read→Prop)(e:ActualFirstNativePrimitiveReadAgreement432 (Wt x) (Wt y) agree)
    (hc:ActualFirstNativePrimitiveShapeComp432 (h x) e.fixedShape (h y)):
    ActualFirstNativeResolvedHeldBankReadEq432 (actualOldNativeResolvedHeldFixedWick432 W Wt h keep)
      (actualOldNativeResolvedHeldFixedReads432 W Wt h keep) x y agree:=by
  exact ⟨actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.plus hc.plus,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.J hc.J,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.minus hc.minus,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.P hc.P,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.Pc hc.Pc,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.M0 hc.M0,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.Mc hc.Mc,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.Ep hc.Ep,
    actualFirstNativeHeldFixedPathReadEq432 _ _ _ _ _ _ x y agree e.Eh hc.Eh⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeResolvedHeldBankReadEq432
