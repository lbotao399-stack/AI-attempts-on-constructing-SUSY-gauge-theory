import ActualOldActualAffineFReadAgreement432

/-! Exact copied-frame record equality supplied by original
shared protected table geometry and actual strict uniqueness.
Two endpoint roots are identified in their one original local
normalized coordinate branch; same all-order complete physical
pair/connector reads. No independent fitted DQ equality.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
  (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (h:ActualFirstSignedChannel432)(b:Link M.val)
local notation "U" => actualOldOrdinaryCopiedField432 N step.L V
local notation "U'" => actualOldOrdinaryCopiedField432 N step.L V'
local notation "Us" => actualOldOrdinarySignedCopyNative432 step cutF V h
local notation "Us'" => actualOldOrdinarySignedCopyNative432 step cutF V' h
local notation "A" => T.sites h
local notation "A'" => T'.sites h
local notation "W" => fun y=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) A.lift (A.order y)

theorem actualOldCopiedSharedBondRecordEq432
    (hLift:A.lift=A'.lift)(hRoot:A.r0=A'.r0)(hMember:A.member=A'.member)
    (hOrder:∀y∈({b.1,advance b.1 b.2}:Finset (Site M.val)),A.order y=A'.order y)
    (domain:Site M.val→Set (FrameVec I))
    (hroot:∀y∈({b.1,advance b.1 b.2}:Finset (Site M.val)),A.z y∈domain y ∧ A'.z y∈domain y)
    (hUnique:∀y∈({b.1,advance b.1 b.2}:Finset (Site M.val)),
      ∀z∈domain y,actualFrameY Us (W y) 0 z=0→z=A.z y)
    (hread:∀e∈T.physicalDQReads h b,U e=U' e):
    T.bond h b=T'.bond h b:=by
  classical
  have hsite:∀y∈({b.1,advance b.1 b.2}:Finset (Site M.val)),A.z y=A'.z y:=by
    intro y hy
    have hY:actualFrameY Us' (W y) 0 (A'.z y)=0:=by
      rw [hLift,hOrder y hy]
      exact T'.stationary h y
    have hRead:∀e∈actualFrameFullReadLinks (W y),Us e=Us' e:=by
      intro e he
      apply actualOldCopiedSignedReadEq432 h e
      apply hread
      apply Finset.mem_image.mpr
      refine ⟨e,?_,rfl⟩
      have hfull:=actualFirstChosenFrameReads_subset432
        (fineCenter step.L step.hL hNM y) A.lift (A.order y) he
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hfull)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hfull)
    exact actualOldProtectedCopiedRootReadEq432 (W y) Us Us' 0 (A.z y) (A'.z y) (domain y)
      hRead (hroot y hy).1 (hroot y hy).2 (T.stationary h y) hY (hUnique y hy)
  have hL:=hsite b.1 (by simp)
  have hR:=hsite (advance b.1 b.2) (by simp)
  have hoL:=hOrder b.1 (by simp)
  have hoR:=hOrder (advance b.1 b.2) (by simp)
  unfold ActualOldOrdinarySharedReferenceTable432.bond actualFirstSharedSiteBondRecord432
  congr
end
end Step17Source.Occupied.Marked
