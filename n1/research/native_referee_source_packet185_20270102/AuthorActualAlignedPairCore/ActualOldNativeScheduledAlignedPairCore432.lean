import ActualOldNativeScheduledHeldPairReadSupport432

/-! The literal corrected common raw-frame reference of Dec31 §2:
C_rep clipped in the repaired-reference tree gauge, then undone by
the RAW tree frame. This is the original commonFine_exact expression;
original common cap is imported separately, not reproved here. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeAlignedCompatibleFine432 (L:ℕ)(Ustar:Config m)(V Vs:Config n)
    (F:ActualOldNativeAuxiliaryForestPaths432 n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (actualOldNativeAuxiliaryUndoFrame432 V F)
    (clippedField (gaugeFrame (fun x=>(actualOldNativeAuxiliaryUndoFrame432 Vs F x)⁻¹) Vs)
      (centeredReplica L Ustar) d0 χ)

def actualOldNativeHeldAlignedScheduledCore432 {FineCell CoarseCell:Type}
    (L:ℕ)(V:Config n)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell))
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (d0:ℝ)(χ:ℝ→ℝ)(F:ActualOldNativeAuxiliaryForestPaths432 n):ActualOldNativeHeldPair432 n m:=
  let Vs:=actualOldNativeScheduledReference432 V gf CF aF RF rankF netF KF
  let Us:=actualOldNativeScheduledReference432 U gc CC aC RC rankC netC KC
  ⟨Vs,Us,actualOldNativeAlignedCompatibleFine432 L Us V Vs F d0 χ,
    repairedFine L Us V (actualOldNativeAuxiliaryUndoFrame432 V F) d0 χ⟩

/-- Raw column and both repaired reference fields are preserved;
only the intermediate compatible fine reference is corrected. -/
theorem actualOldNativeHeldAlignedScheduledCoreFields432 {FineCell CoarseCell:Type}
    (L:ℕ)(V:Config n)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell))
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (d0:ℝ)(χ:ℝ→ℝ)(F:ActualOldNativeAuxiliaryForestPaths432 n):
    let old:=actualOldNativeHeldScheduledSameX432 L V U gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χ F
    let p:=actualOldNativeHeldAlignedScheduledCore432 L V U gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χ F
    p.Vstar=old.Vstar∧p.Ustar=old.Ustar∧p.Vcolumn=old.Vcolumn∧p.Vf=actualOldNativeAlignedCompatibleFine432 L p.Ustar V p.Vstar F d0 χ:=by
  exact ⟨rfl,rfl,rfl,rfl⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldAlignedScheduledCore432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldAlignedScheduledCoreFields432
