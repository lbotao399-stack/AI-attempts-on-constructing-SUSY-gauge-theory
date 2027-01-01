import ActualOldLaterInheritedUsedGaussianRead432
import ActualOldPhysicalAssignmentRelabelVectorEq432

/-! Literal complete per-assignment read equality for a later
old physical marked step (no new raw birth), on two unused
completions of the same original selected used union. Prior
marked E/K is evaluated only on its chosen external subset,
and current actual O/C assignment transports by true shape. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T T':ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W W':ActualOldResolvedWick432 N M Read)
variable {agree:Read→Prop}

theorem actualOldLaterInheritedAssignmentReadEq432
    (odd:Mark→Bool)(I:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))(hlen:choices.length=O.keys.length)
    (u u':ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A C:Finset (SignedSlot (Slot N.val)))(d0:ℂ)
    (G G':OldInheritedExt432 M.val)(d:ActualOldLaterInheritedWickAssignment432 W A C)
    (ho:ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W).reads
      (actualOldResolvedOpen432 N M W').reads agree)
    (hc:ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W).reads
      (actualOldResolvedPair432 N M W').reads agree)
    (priorRead:ActualOldChronologicalInheritedKey432 D R P→Finset Mark→List Read)
    (graph contour:List Read)
    (hAll:∀r∈actualOldLaterInheritedAssignedReads432 D R P O W priorRead choices hlen
      u graph contour A C d,agree r)
    (hPrior:∀i:Fin O.keys.length,
      (T.entry D R P (O.keys.get i)) (choices.get ⟨i.val,hlen.symm ▸ i.isLt⟩).1=
      (T'.entry D R P (O.keys.get i)) (choices.get ⟨i.val,hlen.symm ▸ i.isLt⟩).1)
    (hComp:u.term=u'.term)(hGraph:G=G'):
    actualOldLaterInheritedMarkAssignedVector432 D R P O T W odd I h choices u A C d0 G d=
    actualOldLaterInheritedMarkAssignedVector432 D R P O T' W' odd I h choices u' A C d0 G'
      (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C) ho hc d):=by
  have hprior:
      actualOldChronologicalInheritedChoice432 odd (O.keys.map (T.entry D R P)) I choices=
      actualOldChronologicalInheritedChoice432 odd (O.keys.map (T'.entry D R P)) I choices:=by
    apply actualOldChronologicalInheritedChosenReadEq432 odd _ _ choices I
      (by simp) (by simpa using hlen)
    intro i
    simpa only [List.get_map] using hPrior ⟨i.val,by simpa using i.isLt⟩
  have hW:=actualPhysicalAssignmentTransportVectorEq432
    (actualOldLaterInheritedThreeListKey432 A C) ho hc
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 d h
    (fun e he=>hAll e (by simp [actualOldLaterInheritedAssignedReads432,
      actualCompleteMarkedAssignmentReads432,he]))
  unfold actualOldLaterInheritedMarkAssignedVector432
  rw [hprior,hComp,hGraph,hW]

end
end Step17Source.Occupied.Marked
