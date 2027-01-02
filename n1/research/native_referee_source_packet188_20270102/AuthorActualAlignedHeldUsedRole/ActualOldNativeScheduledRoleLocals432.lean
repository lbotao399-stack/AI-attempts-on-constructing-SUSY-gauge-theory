import ActualOldNativeAlignedScheduledRepairCore432
import ActualOldNativeCorrectedRoleMembership432
import ActualOldNativeCorrectedAlignedRoleLocal432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

def rawReads (role:List (ActualOldCorrectedPhysicalRead432 n m))(guardRaw:Finset (Link n)):Finset (Link n):=
  actualOldNativeCorrectedRawRoleSet432 role (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag) R.CF guardRaw

variable (role:List (ActualOldCorrectedPhysicalRead432 n m))(guards:Finset (Link n))(V V':Config n)
variable (hS:∀e∈R.rawReads role guards,V e=V' e)
include hS
theorem rawLocal (e:Link n)(he:Sum.inl (.raw e)∈role):V e=V' e:=
  hS e (actualOldNativeCorrectedRawMem432 role _ R.CF guards e he)

theorem columnLocal (e:Link n)(he:Sum.inl (.column e)∈role):(R.pair V).Vcolumn e=(R.pair V').Vcolumn e:=
  actualOldNativeColumnLocal432 R.L V V' R.V R.V R.gc R.CC R.aC R.RC R.rankC R.netC R.KC
    (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag) R.d0 R.χ e
    (fun l hl=>hS l (actualOldNativeCorrectedColumnMem432 role _ R.CF guards e he l hl)) (fun _ _=>rfl)

theorem incomingLocal (e:Link n)(he:Sum.inl (.incoming e)∈role):(R.pair V).Vstar e=(R.pair V').Vstar e:=
  actualOldNativeScheduledReferenceLocal432 V V' R.gf R.CF R.aF R.RF R.rankF R.netF R.KF e
    (fun l hl=>hS l (actualOldNativeCorrectedIncomingMem432 role _ R.CF guards e he l hl))

omit hS in
theorem coarseLocal:(R.pair V).Ustar=(R.pair V').Ustar:=rfl

theorem alignedLocal (e:Link n)(he:Sum.inr e∈role):(R.pair V).Vf e=(R.pair V').Vf e:=
  actualOldNativeCorrectedAlignedRoleLocal432 role R.L V V' R.V R.gf R.gc R.CF R.CC R.aF R.aC R.RF R.RC
    R.rankF R.rankC R.netF R.netC R.KF R.KC (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag)
    R.d0 R.χ guards hS e he
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.rawLocal
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.columnLocal
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.incomingLocal
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.alignedLocal
