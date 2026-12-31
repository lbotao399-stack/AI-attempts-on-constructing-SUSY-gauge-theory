import ActualOldExceptionalMarkOwnerGraphJoin432

/-! The bare failed-raw-mark branch (Fixed Marks §2) has a
literal failed plaquette in its guardRaw stencil. Its existing
Startup restored owner and actual complete mark support meet
at the stored plaquette parent even when that link is only an
eligibility TEST rather than a numerical path argument. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFlaggedCorrectionOwner851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {FineCell CoarseCell : Type} (L : ℕ) (F : ActualAuxiliaryForestPaths n)
variable (CF : CellComplex (n:=n) (Cell:=FineCell))
variable (CC : CellComplex (n:=m) (Cell:=CoarseCell))

theorem actualOldGuardPlaquetteAnchorSupport432
    (r : ActualOldPhysicalSupportRecord432 (n:=n) (m:=m))
    (p : OldPlaquetteIndex n)
    (hp : (p.1,p.2.1) ∈ r.guardRaw) :
    nativeCenteredParent (m:=m) L p.1 ∈ r.support L F CF CC := by
  let e : Link n := (p.1,p.2.1)
  have hfull : e ∈ ActualOldPhysicalRead432.fullRawSet r.reads F CF r.guardRaw := by
    unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  apply (actualOldCompleteRawEndpointParent432 L F CF CC r.reads r.guardRaw r.guardCoarse
    r.structural e hfull)
  simp [actualOldFineLinkParentSites432,e]

/-- For every actual raw omitted-good test choose an actual failed
positive p. B1's existing same owner contains its true physical p,
rather than generating an independent marked K seed. -/
theorem actualOldFailedGuardMarkOwnerOverlap432
    (t : ℝ) (U : Config n) (r0 : ℕ)
    (p : OldPlaquetteIndex n) (hfail : p ∈ actualOldStartupFailed432 t U)
    (source : ActualOldPhysicalSupportRecord432 (n:=n) (m:=m))
    (hguard : (p.1,p.2.1) ∈ source.guardRaw)
    (reads : List (ActualOldPhysicalRead432 n m))
    (guardRaw : Finset (Link n)) (guardCoarse : Finset (Link m))
    (extra : Finset (NativeSite m)) :
    let D := actualOldStartupFlagGeometry432 t U r0
    ∃ hp : actualOldStartupTouched432 D.flags p,
      ∃ y : NativeSite m, y ∈ source.support L F CF CC ∧
        y ∈ (actualOldStartupOwnerSupportRecord432 D L (D.owner432 p hp)
          reads guardRaw guardCoarse extra).support L F CF CC := by
  intro D
  have hp0 : p.2.1 < p.2.2 := (Finset.mem_filter.mp hfail).2.1
  have hp1 : p.1 ∈ actualOldPlaquetteCorners432 p := by
    simp [actualOldPlaquetteCorners432]
  have hf : p.1 ∈ D.flags := Finset.mem_biUnion.mpr ⟨p,hfail,hp1⟩
  have hp : actualOldStartupTouched432 D.flags p :=
    ⟨hp0,fun hd => (Finset.disjoint_left.mp hd) hf hp1⟩
  exact ⟨hp,nativeCenteredParent L p.1,
    actualOldGuardPlaquetteAnchorSupport432 L F CF CC source p hguard,
    actualOldKOwnerAnchorSupport432 D L F CF CC p hp reads guardRaw guardCoarse extra⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldGuardPlaquetteAnchorSupport432
#print axioms Step17Source.Occupied.Marked.actualOldFailedGuardMarkOwnerOverlap432
