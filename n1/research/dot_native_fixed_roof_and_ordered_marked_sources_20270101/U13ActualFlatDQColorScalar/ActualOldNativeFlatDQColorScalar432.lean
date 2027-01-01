import ActualOldNativeSameBorelFlatFrameZero432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldFlatProtectedMeanTangent432
/-! Literal same-tag signed V=1 copied predictor DQ, not a new
independent fitted table: actual flat Borel zero coordinates and
the original rooted-linear derivative give color scalar entries. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
theorem actualOldNativeFlatSumSignedZero432(x:Site n)(p:List Step):
    sumSigned (0:Cochain n) x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,ih]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeFlatRootedBondZero432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    actualFirstRecordRootedBondLinear432 D 0=0:=by
  simp [actualFirstRecordRootedBondLinear432,rootedBond,frameResponse,actualOldNativeFlatSumSignedZero432]
theorem actualOldNativeFlatDirectDQColorScalar432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (q:Link N.val)(c d:Fin 3):
    actualOldDirectReferenceDQValue432 N (fun _=>1) D c (q,d)=
      (if c=d then 1 else 0)*actualFirstRecordRootedBondLinear432 D (fun e=>if e=q then 1 else 0):=by
  rw [actualOldDirectFlatMeasuredDQ432 N hL D hzL hzR]
  by_cases hc:c=d
  · subst d
    simp [actualOldDirectFrameInput432]
  · have h0:(fun e=>actualOldDirectFrameInput432 N (q,d) (e,c))=(0:Cochain N.val):=by
      funext e
      simp [actualOldDirectFrameInput432,hc]
    rw [h0,actualOldNativeFlatRootedBondZero432]
    simp [hc]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
theorem actualOldNativeFlatSignedCopiedField432(h:ActualOldNativeAffineChannel432):
    actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L (1:Config M.val)) h=(fun _=>1):=by
  funext e
  simp [actualOldNativeAffineSignedField432,centeredReplica]
theorem actualOldNativeFlatAffineChosenBondZero432
    (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (h:ActualOldNativeAffineChannel432)(e:Link M.val):
    let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T (1:Config M.val) h e
    D.zL=0 ∧ D.zR=0:=by
  unfold actualOldNativeAffineChosenBond432 actualOldNativeAffineChosenTable432
    actualFirstSharedSiteBondRecord432 actualOldNativeSameBorelSharedTable432
  dsimp only
  rw [actualOldNativeFlatSignedCopiedField432]
  exact ⟨actualOldNativeSameBorelFlatFrameZero432 (hNM:=hNM) (T h) e.1,
    actualOldNativeSameBorelFlatFrameZero432 (hNM:=hNM) (T h) (advance e.1 e.2)⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSumSignedZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatRootedBondZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatDirectDQColorScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSignedCopiedField432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatAffineChosenBondZero432
