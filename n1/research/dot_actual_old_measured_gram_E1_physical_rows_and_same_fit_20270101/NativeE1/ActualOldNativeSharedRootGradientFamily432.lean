import ActualOldNativeSharedRootGradient432
import ActualOldNativeFineCenterCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- The actual common lift, root and ordered sample membership
supplied by the original translated patch roster. The selected
preliminary order may vary at every endpoint and bond. -/
structure ActualOldSharedRootRecords432 (hL:0<L)(hNM:N.val=L*M.val) where
  D:Site M.val→Fin 4→ActualFirstProtectedBondRecord432 N (I:=I) L J
  lift:I→LiftVector
  r0:I
  member:ActualFirstVariableOffsetChoice L J→I
  left:∀ y i,(D y i).rootL=fineCenter L hL hNM y
  right:∀ y i,(D y i).rootR=fineCenter L hL hNM (advance y i)
  axis:∀ y i,(D y i).axis=i
  sameLift:∀ y i,(D y i).lift=lift
  sameRoot:∀ y i,(D y i).r0=r0
  sameMember:∀ y i,(D y i).member=member
def actualOldNativeSharedRootPotential432
    {hL:0<L}{hNM:N.val=L*M.val}(G:ActualOldSharedRootRecords432 (I:=I) (J:=J) hL hNM)
    (A:Cochain N.val)(y:Site M.val):ℝ:=
  -actualOldNativeRootedFrameAverage432 (fineCenter L hL hNM y) G.lift
    (Equiv.refl (Fin 4)) G.r0 G.member A
theorem actualOldNativeSharedRootGradient432
    {hL:0<L}{hNM:N.val=L*M.val}(G:ActualOldSharedRootRecords432 (I:=I) (J:=J) hL hNM)
    (A:Cochain N.val)(y:Site M.val)(i:Fin 4):
    actualFirstRecordRootedBondLinear432 (G.D y i) A=
      actualOldNativeRecordStraight432 (G.D y i) A+
        actualOldNativeSharedRootPotential432 G A (advance y i)-
        actualOldNativeSharedRootPotential432 G A y:=by
  rw [actualOldNativeRecordRootCorrection432,G.left y i,G.right y i,G.sameLift y i,
    G.sameRoot y i,G.sameMember y i]
  rw [actualOldNativeRootedFrameAverageOrder432 _ _ (G.D y i).σL (Equiv.refl (Fin 4)),
    actualOldNativeRootedFrameAverageOrder432 _ _ (G.D y i).σR (Equiv.refl (Fin 4))]
  unfold actualOldNativeSharedRootPotential432
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRootGradient432
