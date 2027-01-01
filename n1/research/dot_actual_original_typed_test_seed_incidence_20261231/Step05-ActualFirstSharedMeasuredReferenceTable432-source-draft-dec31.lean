import Step05ActualFirstSharedProtectedSitePsi432
import ActualFirstAllChannelMeasuredAffineTable432
import ActualFirstRecordStationaryK1Rooted432

/-! One original actual site frame per signed channel and site,
then literal per-bond record table. No independently fitted left
and right frame. Actual physical signed-channel law and unique-root
guard remain the selected source. The old K1 receipt is discharged
by author's literal per-record finite derivative theorem. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

def actualFirstSharedMeasuredReferenceTable432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (S:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (hY:∀h:H,∀y:Site M.val,
      let Vbar:=sourceConfig N cutN
        (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
      actualFrameY Vbar (actualOrderedFrameTable
        (fineCenter step.L step.hL hNM y) (S h).lift ((S h).order y)) 0 ((S h).z y)=0):
    ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy where
  data h b:=actualFirstSharedSiteBondRecord432 N M step.L step.J (S h) step.hL hNM b
  rootL h b:=rfl
  rootR h b:=rfl
  axis h b:=rfl
  stationaryL h b:=hY h b.1
  stationaryR h b:=hY h (advance b.1 b.2)

/-- Actual rooted response decomposes with a single psi_y at every
bond endpoint; this follows by the literal shared table, no new
numerical compatibility premise. -/
theorem actualFirstSharedReferenceBondPsi432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (S:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (hY:∀h:H,∀y:Site M.val,
      let Vbar:=sourceConfig N cutN
        (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
      actualFrameY Vbar (actualOrderedFrameTable
        (fineCenter step.L step.hL hNM y) (S h).lift ((S h).order y)) 0 ((S h).z y)=0)
    (h:H)(b:Link M.val)(a:Cochain N.val):
    let D:=(actualFirstSharedMeasuredReferenceTable432 step hNM cutN centerMID Ucopy S hY).data h b
    actualFirstRecordRootedBondLinear432 D a=
      actualFirstRecordCenteredQ1432 D a+
        actualFirstSharedSitePsi432 N M step.L step.J (S h) step.hL hNM (advance b.1 b.2) a-
        actualFirstSharedSitePsi432 N M step.L step.J (S h) step.hL hNM b.1 a:=
  actualFirstSharedSiteBondPsi_eq432 N M step.L step.J (S h) step.hL hNM b a

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSharedReferenceBondPsi432
