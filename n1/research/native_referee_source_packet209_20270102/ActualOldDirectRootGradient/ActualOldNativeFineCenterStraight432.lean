import ActualOldNativeFineCenterCore432
import ActualOldReplicaCoordAdvanceCore432
import OriginalActualNativeSignedRootedPredictor851
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
private def centerCoord432(x:Site n)(j:Fin 4):ZMod n:=((coord x j).val:ZMod n)
private theorem centerCoordAdvance432(x:Site n)(i j:Fin 4):
    centerCoord432 (advance x i) j=centerCoord432 x j+if i=j then 1 else 0:=by
  unfold centerCoord432
  rw [coordAdvance]
  by_cases h:i=j
  · subst j
    simp [Fin.val_add,ZMod.natCast_mod]
  · simp [h]
private theorem centerCoordReplicate432(x:Site n)(i j:Fin 4)(k:ℕ):
    centerCoord432 (endSigned x (List.replicate k (.inl i))) j=
      centerCoord432 x j+(if i=j then (k:ZMod n) else 0):=by
  induction k generalizing x with
  | zero=>simp [endSigned]
  | succ k ih=>
    rw [List.replicate_succ]
    change centerCoord432 (endSigned (advance x i) (List.replicate k (.inl i))) j=_
    rw [ih,centerCoordAdvance432]
    by_cases h:i=j <;> simp [h,Nat.cast_succ] <;> ring

/-- Exact old native fine center is L times the coarse coordinate.
A straight positive L-step route reaches the next true native root,
including any coarse-period seam and m=1. -/
theorem actualOldNativeFineCenterStraight432(L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m)(μ:Fin 4):
    endSigned (fineCenter L hL hn y) (List.replicate L (.inl μ))=
      fineCenter L hL hn (advance y μ):=by
  apply siteCoordInjective
  intro j
  change centerCoord432 (endSigned (fineCenter L hL hn y) (List.replicate L (.inl μ))) j=
    centerCoord432 (fineCenter L hL hn (advance y μ)) j
  rw [centerCoordReplicate432]
  unfold centerCoord432
  rw [fineCenterCoord,fineCenterCoord]
  let d:ℤ:=if μ=j then 1 else 0
  have hy:(((coord (advance y μ) j).val:ℤ):ZMod m)=
      ((((coord y j).val:ℤ)+d:ℤ):ZMod m):=by
    push_cast
    simpa [centerCoord432,d] using centerCoordAdvance432 y μ j
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hy
  obtain ⟨k,hk⟩:=hy
  have hN:(n:ℤ)=(L:ℤ)*(m:ℤ):=by exact_mod_cast hn
  have he:(L:ℤ)*(coord (advance y μ) j).val=
      (L:ℤ)*((coord y j).val+d)-(n:ℤ)*k:=by
    rw [hN]
    linear_combination -(L:ℤ)*hk
  have hh:=congrArg (fun a:ℤ=>(a:ZMod n)) he
  push_cast at hh
  simp only [ZMod.natCast_self,zero_mul,sub_zero] at hh
  push_cast
  rw [hh]
  by_cases hj:μ=j <;> simp [d,hj] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineCenterStraight432
