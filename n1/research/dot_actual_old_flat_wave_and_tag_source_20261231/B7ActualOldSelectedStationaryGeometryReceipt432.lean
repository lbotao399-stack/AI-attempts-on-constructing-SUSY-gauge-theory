import B7ActualOldOneForestSelectedPhysicalChart432
import ActualOrdinaryPhysicalStationaryRectangle432

/-! One geometry for actual OLD selected protected copied-field
site table and ideal flat stationary predictor derivative data.
No nonflat fit values are substituted into the stationary
Taylor data: only actual patch lifts, true member/roots, and
the original site-order geometry are reused. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

namespace ActualOldOrdinarySharedReferenceTable432

/-- At centered coarse coordinate y, the actual native coarse
root is the inverse siteEquiv at y+actualCenteredCoarseShift.
Use its one selected preliminary axial order; not order indexed
at a different physical translated site. -/
def flatOrderFromSelected (cutC:Paper.Lattice M)(y:Paper.Lattice M):FrameOrder:=
  (T.sites actualFirstIdentityChannel432).order
    ((siteEquiv M cutC).symm (y+actualCenteredCoarseShift M cutC))

/-- True geometry of the SAME actual selected site table
supplies the flat stationary native reference predictor input.
At identity the true minimizing frame is recomputed by the
original flat analytic formula, not T's nonflat z. -/
def flatStationaryDataFromSelected (cutC:Paper.Lattice M):
    ActualOrdinaryStationaryPredictorData N M step.L step.J I:=
  let D:=T.sites actualFirstIdentityChannel432
  actualOrdinaryPredictorDataFromPatches step hNM cutC D.lift D.r0
    (T.flatOrderFromSelected cutC) (fun d=>⟨D.member d,D.memberLift d⟩)

/-- The native chosen-membership proof in the flat ideal donor
returns precisely the selected site's true member when the
physical patch lift is injective, not merely the same endpoint
mod period. The two endpoints use the same ordered offset d. -/
theorem flatStationaryData_member_eq
    (cutC:Paper.Lattice M)
    (hinj:Function.Injective (T.sites actualFirstIdentityChannel432).lift)
    (b:Paper.Lattice M×Fin 4)(d:ActualFirstVariableOffsetChoice step.L step.J):
    let D:=T.sites actualFirstIdentityChannel432
    let R:=(T.flatStationaryDataFromSelected cutC).bonds b
    R.left d=D.member d ∧ R.right d=D.member d:=by
  let D:=T.sites actualFirstIdentityChannel432
  let hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      D.lift x=actualFirstVariableOffset step.L step.J d:=
    fun d=>⟨D.member d,D.memberLift d⟩
  change (actualOrdinaryBondRosterFromLifts (n:=N.val) step.L step.J
      b.2 D.r0 D.r0 D.lift D.lift hcover hcover).left d=D.member d ∧
    (actualOrdinaryBondRosterFromLifts (n:=N.val) step.L step.J
      b.2 D.r0 D.r0 D.lift D.lift hcover hcover).right d=D.member d
  constructor
  · apply hinj
    rw [actualOrdinaryBondRosterFromLifts_left,D.memberLift]
  · apply hinj
    rw [actualOrdinaryBondRosterFromLifts_right,D.memberLift]

theorem flatStationaryData_patch_eq
    (cutC:Paper.Lattice M)(y:Paper.Lattice M):
    (T.flatStationaryDataFromSelected cutC).patch y=
      actualOrderedFrameTable (actualOrdinaryNativeRoot step hNM cutC y)
        (T.sites actualFirstIdentityChannel432).lift (T.flatOrderFromSelected cutC y):=rfl

end ActualOldOrdinarySharedReferenceTable432

variable {Read:Type}

/-- Exact current stationary geometry binding at same stage and
same actual copied physical chart. Genuine unique original
patch site enumeration makes member choice the true member;
root/patch lift frame orders and physical cut retained.
No equality of nonflat z and identity minimizing z. -/
structure ActualOldStationarySelectedGeometryReceipt432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read I)
    (V:Config M.val)
    (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF V):Prop where
  patchInjective:Function.Injective (T.sites actualFirstIdentityChannel432).lift
  data_eq:S.source.measured.template.common.data=
    T.flatStationaryDataFromSelected S.source.measured.template.common.cutC


/-- Direct top measured state from literal current shared selected
geometry. Fields used by the stationary solve are the actual
flat geometry generated above; actual nonflat minimizing z remain
only in the physical selected dQ table. -/
def actualOldWilsonTopMeasuredFromSelectedGeometry432
    (topMeshes:ActualFlagshipWilsonTopFamily432)
    (row:ActualOrdinaryRowConstants)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)(incOut:ActualStationaryAxisIncidence M)
    (lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredSharedRowState432 N M Read I :=
  actualOldWilsonTopSharedRowState432 topMeshes step hNM row
    (T.flatStationaryDataFromSelected cutC) cutF cutC forest incIn incOut lo hi η K a readX readC

variable {P:ℕ+}{PrevRead PrevI:Type}
  [Fintype PrevI][Nonempty PrevI][DecidableEq PrevI]

/-- Same chronological adjacent state, with the actual current
protected site table already indexed by the preceding physical
output cut and this genuine new original current step. No
independent current predictor geometry array. -/
def actualOldWilsonNextMeasuredFromSelectedGeometry432
    (prev:ActualOldWilsonMeasuredSharedRowState432 P N PrevRead PrevI)
    (meshes:ActualFlagshipBareRectangleMeshFamily432
      prev.source.measured.template.common.gaugeStep)
    (step':ActualOrdinaryHistoryStep)(hNM':N.val=step'.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (hrow:ActualOldAdjacentMeasuredRow432 prev.source.measured.template.common.row row)
    (V':Config M.val)
    (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step' hNM'
      prev.source.measured.template.common.cutC V')
    (cutC:Paper.Lattice M)(forest:ActualAuxiliaryForestPaths N.val)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredSharedRowState432 N M Read I :=
  prev.next meshes step' hNM' row hrow (T'.flatStationaryDataFromSelected cutC)
    cutC forest incOut lo hi η K a readX readC

end Step17Source.Occupied.Marked
