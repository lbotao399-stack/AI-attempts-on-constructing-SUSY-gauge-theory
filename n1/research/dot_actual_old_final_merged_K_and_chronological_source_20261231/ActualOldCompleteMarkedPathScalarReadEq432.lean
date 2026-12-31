import ActualOldCompleteChosenDuhamelAssignment432
import ActualOldCompleteRawMarkReadEq432
import ActualOldSelectedDuhamelReadEq432

/-! Same actual old selected carrier scalar on two equal
complete read rosters. Explicit numbered old E/optional values,
existing K base without collar, true physical k factors and
actual complete chosen Duhamel words. No separate vacuum
scalar or final coefficient agreement hypothesis is used. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n](D:ActualOldStartupFlagGeometry432 (n:=n))

theorem actualOldOwnedCollarScalarReadEq432(U V:Config n)(A:D.Owner432)
    (hr:∀p∈actualOldOwnedCollarRoster432 D A,∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldOwnedCollarScalar432 D U A=actualOldOwnedCollarScalar432 D V A:=by
  unfold actualOldOwnedCollarScalar432
  apply Finset.prod_congr rfl
  intro p hp
  exact actualOldCollarFactorReadEq432 p U V (hr p hp)

theorem actualOldSelectedKValueReadEq432(U V:Config n)
    (base base':D.Owner432→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ))(A:D.Owner432)
    (hb:base A=base' A)
    (hr:∀p∈actualOldOwnedCollarRoster432 D A,∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldSelectedKValue432 D U base hit A=
      actualOldSelectedKValue432 D V base' hit A:=by
  unfold actualOldSelectedKValue432
  rw [hb]
  cases hit with
  | none=>rw [actualOldOwnedCollarScalarReadEq432 D U V A hr]
  | some q=>
    rcases q with ⟨B,p,v⟩
    split
    · unfold actualOldOwnedCollarScalarReplace432
      split
      · congr 2
        apply Finset.prod_congr rfl
        intro q hq
        exact actualOldCollarFactorReadEq432 q U V (hr q (Finset.mem_of_mem_erase hq))
      · rw [actualOldOwnedCollarScalarReadEq432 D U V A hr]
    · rw [actualOldOwnedCollarScalarReadEq432 D U V A hr]

theorem actualOldSelectedKProductReadEq432(U V:Config n)
    (base base':D.Owner432→OldInheritedExt432 n)
    (hit hit':Option (D.Owner432×OldPlaquetteIndex n×ℂ))
    (owners:List D.Owner432)(hh:hit=hit')
    (hb:∀A∈owners,base A=base' A)
    (hr:∀A∈owners,∀p∈actualOldOwnedCollarRoster432 D A,∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldSelectedKProduct432 D U base hit owners=
      actualOldSelectedKProduct432 D V base' hit' owners:=by
  subst hit'
  unfold actualOldSelectedKProduct432
  congr 1
  apply List.map_congr_left
  intro A hA
  exact actualOldSelectedKValueReadEq432 D U V base base' hit A (hb A hA) (hr A hA)

section Branch
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (SignedSlot (Slot M.val))]
variable (D0:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D0 E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D0 R (x:=x))

/-- Region list equality is at the literal actual selected
Duhamel words (same structural records and whole charge),
supplied pathwise by ActualOldSelectedDuhamelReadEq432.
Original physical region order and exact whole CAR are identical. -/
theorem actualOldSelectedDuhamelComparisonListEq432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions regions':List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))
    (h:(regions.map (fun R=>R.wordTerms J))=(regions'.map (fun R=>R.wordTerms J))):
    actualOldSelectedDuhamelComparison432 regions J=actualOldSelectedDuhamelComparison432 regions' J:=by
  unfold actualOldSelectedDuhamelComparison432
  rw [List.map_reverse,List.map_reverse,h]

theorem actualOldCompleteMarkedPathScalarReadEq432(β h t:ℝ)(U V:Config N.val)(α:Fin 2)
    (oldScalar oldScalar':E→ℂ)(optionalScalar optionalScalar':S→ℂ)
    (baseK baseK':D0.Owner432→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions regions':List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ)
    (hraw:∀e∈actualOldCompleteRawMarkReads432 B.mark,U e=V e)
    (hold:∀e∈R.oldE,oldScalar e.1=oldScalar' e.1)
    (hopt:∀s∈R.optionalS,optionalScalar s=optionalScalar' s)
    (hbase:∀A∈R.owners,baseK A=baseK' A)
    (hK:∀A∈R.owners,∀p∈actualOldOwnedCollarRoster432 D0 A,
      ∀e∈actualOldPlaquetteRead p,U e=V e)
    (hcomp:(regions.map (fun R=>R.wordTerms J))=(regions'.map (fun R=>R.wordTerms J))):
    actualOldCompleteMarkedPathScalar432 D0 R B β h t U α oldScalar optionalScalar baseK J regions d0=
      actualOldCompleteMarkedPathScalar432 D0 R B β h t V α oldScalar' optionalScalar' baseK' J regions' d0:=by
  have hE:(R.oldE.map (fun e=>oldScalar e.1))=(R.oldE.map (fun e=>oldScalar' e.1)):=
    List.map_congr_left hold
  have hS:(R.optionalS.map optionalScalar)=(R.optionalS.map optionalScalar'):=
    List.map_congr_left hopt
  have hk:=actualOldSelectedKProductReadEq432 D0 U V baseK baseK'
    (actualOldCompleteRawMarkReplacement432 U B.mark)
    (actualOldCompleteRawMarkReplacement432 V B.mark) R.owners
    (actualOldCompleteRawMarkReplacementReadEq432 U V B.mark hraw) hbase hK
  unfold actualOldCompleteMarkedPathScalar432
  rw [actualOldCompleteRawMarkLocalReadEq432 β h t U V α B.mark hraw,hE,hS,hk,
    actualOldSelectedDuhamelComparisonListEq432 J regions regions' hcomp]

end Branch
end
end Step17Source.Occupied.Marked
