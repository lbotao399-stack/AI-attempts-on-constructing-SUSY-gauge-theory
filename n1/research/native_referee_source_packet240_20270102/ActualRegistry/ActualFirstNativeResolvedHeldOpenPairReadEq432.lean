import ActualFirstNativeHeldPairReadEq432
import ActualFirstNativeResolvedHeldBankReadEq432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}
theorem actualFirstNativeResolvedHeldOpenPairReadEq432
    {P:ActualOldNativeHeldResolvedWick432 Z n m}{R:ActualOldNativeResolvedHeldReads432 P Read}
    {x y:Z}{agree:Read→Prop}(h:ActualFirstNativeResolvedHeldBankReadEq432 P R x y agree):
    ActualFirstNativeHeldPathReadEq432 (actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh) R.openReads x y agree ∧
      ActualFirstNativeHeldPathReadEq432 (actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc) R.pairReads x y agree:=
  ⟨actualFirstNativeHeldOpenReadEq432 h.plus h.J h.Pc h.minus h.P h.Ep h.Eh,
   actualFirstNativeHeldPairReadEq432 h.plus h.J h.Pc h.minus h.P h.M0 h.Mc⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeResolvedHeldOpenPairReadEq432
