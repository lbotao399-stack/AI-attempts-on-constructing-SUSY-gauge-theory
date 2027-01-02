import ActualFirstNativeResolvedHeldOpenPairReadEq432
import ActualFirstNativeFixedWickAssignmentReadEq432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSignedWickAssignmentRead851 OriginalActualThreeListArgumentMatrices948
  OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}
variable [LinearOrder (SignedSlot (Slot m))]
theorem actualFirstNativeResolvedHeldAssignmentReadForAllKeep432
    (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))(x y:Z)(agree:Read→Prop)
    (hrBank:∀keep:ActualOldNativePrimitiveKeep432 W,
      ActualFirstNativeResolvedHeldBankReadEq432 (actualOldNativeResolvedHeldFixedWick432 W Wt h keep)
        (actualOldNativeResolvedHeldFixedReads432 W Wt h keep) x y agree)
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))
    (slotRead:ActualSlots (Slot n)→List Read)(outRead:SignedSlot (Slot m)→List Read)(scale:ℝ):
    ∀keep:ActualOldNativePrimitiveKeep432 W,
      let P:=actualOldNativeResolvedHeldFixedWick432 W Wt h keep
      let R:=actualOldNativeResolvedHeldFixedReads432 W Wt h keep
      let O:=actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh
      let C:=actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc
      ∀d:ActualPhysicalAssignment key O.shape C.shape,
        (∀r∈actualPhysicalAssignmentReads432 key O.shape C.shape R.openReads R.pairReads slotRead outRead d,agree r)→
        (∏i,actualAssignedCoeff (fun i p=>O.coeff x (key i) p.1 p.2)
          (fun i j p=>C.coeff x (key i) (key j) p) scale i (d i))=
        (∏i,actualAssignedCoeff (fun i p=>O.coeff y (key i) p.1 p.2)
          (fun i j p=>C.coeff y (key i) (key j) p) scale i (d i)):=by
  intro keep P R O C d hr
  have hc:=actualFirstNativeResolvedHeldOpenPairReadEq432 (hrBank keep)
  exact actualFirstNativeFixedWickAssignmentReadEq432 key O C R.openReads R.pairReads slotRead outRead scale hc.1 hc.2 d hr
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeResolvedHeldAssignmentReadForAllKeep432
