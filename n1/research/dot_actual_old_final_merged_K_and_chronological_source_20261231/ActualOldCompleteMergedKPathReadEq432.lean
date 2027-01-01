import ActualOldCompleteMergedKPathAssignment432

/-! Same held read equality for true FINAL merged K, with no
single-initial-owner product. The full chosen exterior base is
obtained by the original same-level reference source; equality
of that base is a separate actual complete assigned read receipt.
All changed raw collar factors remain undivided. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n](D:ActualOldStartupFlagGeometry432 (n:=n))
variable {K:Type}(P:ActualOldMergedSelectedKRoster432 D K)

theorem actualOldMergedKValueReadEq432(U V:Config n)
    (base base':K→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ))(i:K)
    (hb:base i=base' i)
    (hr:∀p∈actualOldMergedKCollarRoster432 D (P.members i),
      ∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldMergedKValue432 D P U base hit i=
      actualOldMergedKValue432 D P V base' hit i:=by
  classical
  have hc:actualOldMergedKCollarScalar432 D P U i=
      actualOldMergedKCollarScalar432 D P V i:=by
    unfold actualOldMergedKCollarScalar432
    apply Finset.prod_congr rfl
    intro p hp
    exact actualOldCollarFactorReadEq432 p U V (hr p hp)
  unfold actualOldMergedKValue432
  rw [hb]
  cases hit with
  | none=>rw [hc]
  | some q=>
    rcases q with ⟨A,p,v⟩
    split
    · congr 2
      apply Finset.prod_congr rfl
      intro q hq
      exact actualOldCollarFactorReadEq432 q U V (hr q (Finset.mem_of_mem_erase hq))
    · rw [hc]

theorem actualOldMergedKProductReadEq432(U V:Config n)
    (base base':K→OldInheritedExt432 n)
    (hit hit':Option (D.Owner432×OldPlaquetteIndex n×ℂ))
    (hh:hit=hit')
    (hb:∀i∈P.keys,base i=base' i)
    (hr:∀i∈P.keys,∀p∈actualOldMergedKCollarRoster432 D (P.members i),
      ∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldMergedKProduct432 D P U base hit=
      actualOldMergedKProduct432 D P V base' hit':=by
  subst hit'
  unfold actualOldMergedKProduct432
  congr 1
  apply List.map_congr_left
  intro i hi
  exact actualOldMergedKValueReadEq432 D P U V base base' hit i (hb i hi) (hr i hi)

section Branch
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (SignedSlot (Slot M.val))]
variable (D0:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K0:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D0 E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D0 R (x:=x))
variable (T:ActualOldFinalMergedKBranchData432 (K:=K0) D0 R)

theorem actualOldCompleteMergedKPathScalarReadEq432(β h t:ℝ)(U V:Config N.val)(α:Fin 2)
    (oldScalar oldScalar':E→ℂ)(optionalScalar optionalScalar':S→ℂ)
    (baseK baseK':K0→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions regions':List (ActualOldSelectedDuhamelRegion432 (Slot N.val)
      (OldPhysicalRead (N:=N)(M:=M))))(d0:ℂ)
    (hraw:∀e∈actualOldCompleteRawMarkReads432 B.mark,U e=V e)
    (hold:∀e∈R.oldE,oldScalar e.1=oldScalar' e.1)
    (hopt:∀s∈R.optionalS,optionalScalar s=optionalScalar' s)
    (hbase:∀i∈T.roster.keys,baseK i=baseK' i)
    (hK:∀i∈T.roster.keys,∀p∈actualOldMergedKCollarRoster432 D0 (T.roster.members i),
      ∀e∈actualOldPlaquetteRead p,U e=V e)
    (hcomp:(regions.map (fun R=>R.wordTerms J))=(regions'.map (fun R=>R.wordTerms J))):
    actualOldCompleteMergedKPathScalar432 D0 R B T β h t U α oldScalar optionalScalar baseK J regions d0=
      actualOldCompleteMergedKPathScalar432 D0 R B T β h t V α oldScalar' optionalScalar' baseK' J regions' d0:=by
  have hE:(R.oldE.map (fun e=>oldScalar e.1))=(R.oldE.map (fun e=>oldScalar' e.1)):=
    List.map_congr_left hold
  have hS:(R.optionalS.map optionalScalar)=(R.optionalS.map optionalScalar'):=
    List.map_congr_left hopt
  have hk:=actualOldMergedKProductReadEq432 D0 T.roster U V baseK baseK'
    (actualOldCompleteRawMarkReplacement432 U B.mark)
    (actualOldCompleteRawMarkReplacement432 V B.mark)
    (actualOldCompleteRawMarkReplacementReadEq432 U V B.mark hraw) hbase hK
  unfold actualOldCompleteMergedKPathScalar432
  rw [actualOldCompleteRawMarkLocalReadEq432 β h t U V α B.mark hraw,hE,hS,hk,
    actualOldSelectedDuhamelComparisonListEq432 J regions regions' hcomp]

end Branch
end
end Step17Source.Occupied.Marked
