import Step05ActualFirstRootedPredictorPsi432
import OriginalActualRepairCompatiblePair851

/-! Actual original §7.1 shares one physical site frame over every
bond occurrence. Build the per-bond protected record from the same
site table, common centered patch and ordered J-fold offset roster.
Native fineCenter/rootSpacing exact; no equality inferred between
arbitrarily independently supplied bond records. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Physical site frame table (one per original root, not one per
bond). Relative patch labels/offset weights are common original
centered data. Nonflat roots z are the literal chosen protected
minimizing frames for the same copied physical input. -/
structure ActualFirstSharedProtectedSiteTable432 where
  periodFit:N.val=L*M.val
  lift:I→LiftVector
  r0:I
  member:ActualFirstVariableOffsetChoice L J→I
  rootLift:lift r0=0
  memberLift:∀d,lift (member d)=actualFirstVariableOffset L J d
  order:Site M.val→FrameOrder
  z:Site M.val→FrameVec I

variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)

def actualFirstSharedSiteBondRecord432 (b:Link M.val):
    ActualFirstProtectedBondRecord432 N (I:=I) L J where
  rootL:=fineCenter L hL hNM b.1
  rootR:=fineCenter L hL hNM (advance b.1 b.2)
  axis:=b.2
  lift:=T.lift
  σL:=T.order b.1
  σR:=T.order (advance b.1 b.2)
  r0:=T.r0
  member:=T.member
  zL:=T.z b.1
  zR:=T.z (advance b.1 b.2)
  rootLift:=T.rootLift
  memberLift:=T.memberLift
  rootSpacing:=by
    exact fineCenterStraightEnd L hL hNM b.1 b.2

def actualFirstSharedSitePsi432 (y:Site M.val)(a:Cochain N.val):ℝ:=
  let W:=actualOrderedFrameTable (fineCenter L hL hNM y) T.lift (T.order y)
  actualFirstRootPsi432 W.site W.pair W.weight T.r0 T.member
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) a

/-- Root-sharing identity derived by the SAME constructed record.
No arbitrary per-bond ψ compatibility hypothesis remains inside
this source specialization. Actual original table still supplied
by same protected minimizing law. -/
theorem actualFirstSharedSiteBondPsi_eq432 (b:Link M.val)(a:Cochain N.val):
    let D:=actualFirstSharedSiteBondRecord432 N M L J T hL hNM b
    actualFirstRecordRootedBondLinear432 D a=
      actualFirstRecordCenteredQ1432 D a+
        actualFirstSharedSitePsi432 N M L J T hL hNM (advance b.1 b.2) a-
        actualFirstSharedSitePsi432 N M L J T hL hNM b.1 a:=by
  dsimp
  rw [actualFirstRecordRootedPsi_eq432 _ hL]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSharedSiteBondPsi_eq432
