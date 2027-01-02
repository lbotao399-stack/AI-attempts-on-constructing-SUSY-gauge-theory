import ActualOldNativeCorrectedPhysicalRoleSets432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCorrectedAlignedRoleLocal432 {FineCell CoarseCell:Type}
    (role:List (ActualOldCorrectedPhysicalRead432 n m))(L:ℕ)
    (V V':Config n)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n:=m) (Cell:=CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (F:ActualOldNativeAuxiliaryForestPaths432 n)(d0:ℝ)(χ:ℝ→ℝ)(guardRaw:Finset (Link n))
    (hS:∀l∈actualOldNativeCorrectedRawRoleSet432 role F CF guardRaw,V l=V' l)
    (e:Link n)(he:Sum.inr e∈role):
    let p:=actualOldNativeHeldAlignedScheduledCore432 L V U gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χ F
    let q:=actualOldNativeHeldAlignedScheduledCore432 L V' U gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χ F
    p.Vf e=q.Vf e:=by
  intro p q
  exact actualOldNativeAlignedReferenceLocal432 L V V' U U gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC F d0 χ e
    (fun l hl=>hS l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,actualOldNativeCorrectedAlignedMem432 role e he,hl⟩))) (fun _ _=>rfl)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedAlignedRoleLocal432
