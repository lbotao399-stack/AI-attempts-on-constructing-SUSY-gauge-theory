import Step05ActualNativeGaugeLiftedCell432
import Step05ActualNativeGaugeJointFamily432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
theorem rawTopNativeGaugeExpandCellLift432(step:ActualOrdinaryHistoryStep)(n:ℕ)(y:LiftVector)(r:MidResidue step.L)(c:Fin 3):
    rawTopNativeGaugeExpandSlot432 step n y r c=
      rawTopNativeLiftedGaugeSlot432 (rawTopNativeExpandFine432 step n) (rawTopNativeGaugeLiftedCellCoord432 step.L y r) c:=by
  let N:=rawTopNativeExpandFine432 step n
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  have h:=rawTopNativeGaugeLiftedCell432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) y r c
  rw [rawTopNativeLiftedNativeCoord432] at h
  exact h
theorem rawTopNativeJointExpandFineCellLift432(step:ActualOrdinaryHistoryStep)(n:ℕ)(y:LiftVector)(r:MidResidue step.L)(j:Fin 4)(c:Fin 3):
    rawTopNativeJointExpandSlot432 step n y (.inl (r,j)) c=
      .inl (rawTopNativePeriodizeLiftJet432 (n:=(rawTopNativeExpandFine432 step n).val) ((rawTopNativeGaugeLiftedCellCoord432 step.L y r,j),c)):=by
  let N:=rawTopNativeExpandFine432 step n
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  have h:=rawTopNativeGaugeLiftedCell432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) y r c
  have he:=congrArg Prod.fst h
  have hcoord:toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)=(fun j=>(y j:ZMod M.val)):=rawTopNativeLiftedNativeCoord432 y
  rw [hcoord] at he
  change Sum.inl ((((rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm
      ((fun j=>(y j:ZMod M.val)),r,c)).1,j),c)=_
  rw [he]
  rfl
theorem rawTopNativeJointExpandFrameCellLift432(step:ActualOrdinaryHistoryStep)(n:ℕ)(y:LiftVector)(c:Fin 3):
    rawTopNativeJointExpandSlot432 step n y (.inr ()) c=
      .inr (rawTopNativePeriodizeLiftSite432 (n:=(rawTopNativeExpandCoarse432 n).val) y,c):=by
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero M.val:=⟨M.ne_zero⟩
  have hcoord:toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)=(fun j=>(y j:ZMod M.val)):=rawTopNativeLiftedNativeCoord432 y
  change Sum.inr ((actualOldNativeSiteEquiv432 M).symm (fun j=>(y j:ZMod M.val)),c)=_
  rw [←hcoord]
  exact congrArg (fun x:Site M.val=>Sum.inr (x,c)) ((actualOldNativeSiteEquiv432 M).symm_apply_apply _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeExpandCellLift432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointExpandFineCellLift432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointExpandFrameCellLift432
