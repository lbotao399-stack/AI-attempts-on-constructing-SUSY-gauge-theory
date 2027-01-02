import ActualOldNativeScheduledRoleValueLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem usedRoleLocal (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) J)(g:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool)
    (role:List (ActualOldCorrectedPhysicalRead432 n m))(guards:Finset (Link n))
    (z:actualOldNativeUsedRoleCoordinates432 w (R.rawReads role guards)→ℝ)(u v:I→ℝ)
    (e:ActualOldCorrectedPhysicalRead432 n m)(he:e∈role):
    let used:=actualOldNativeUsedRoleCoordinates432 w (R.rawReads role guards)
    let V:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z u)
    let V':=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion used z v)
    actualOldNativeCorrectedRoleValue432 V (R.pair V) e=
      actualOldNativeCorrectedRoleValue432 V' (R.pair V') e:=by
  intro used V V'
  exact R.roleLocal role guards V V' (fun l hl=>
    actualOldNativeHeldRoleUsedAgreement432 w A g Ubar UF frozen (R.rawReads role guards) z u v l hl) e he
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.usedRoleLocal
