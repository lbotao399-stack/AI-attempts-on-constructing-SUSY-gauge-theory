import ActualOldNativeAxialSignedInsertion432
import ActualOldNativeAxialTailSquarePrice432
/-! Actual original local axial frame edge price for every
root r in the true rectangle and every ordered axis path.
Use the same extra positive edge, actual tail Stokes and
one fixed root frame; no numerical fit or weak fields.
Source-only. -/
noncomputable section
set_option maxHeartbeats 180000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAxialSlidePathInsert432(U:Config n)(y:Site n)(P S:List Step)(i:Fin 4)(d:ℤ):
    signedTransport U y ((P++axisRoute i (d+1))++S)=signedTransport U y ((P++axisRoute i d)++(.inl i)::S):=by
  let B:=axisRoute i (d+1)
  let A:=axisRoute i d++[Sum.inl i]
  let u:=endSigned y P
  have hT:signedTransport U u A=signedTransport U u B:=actualOldSignedAxisInsertTransport432 U u i d
  have hE:endSigned u A=endSigned u B:=actualOldSignedAxisInsertEnd432 u i d
  have hL:(P++axisRoute i d)++(.inl i)::S=P++(A++S):=by simp [A,List.append_assoc]
  rw [hL]
  change signedTransport U y ((P++B)++S)=signedTransport U y (P++(A++S))
  rw [List.append_assoc]
  calc
    _=signedTransport U y P*signedTransport U u (B++S):=signedTransport_append U y P (B++S)
    _=signedTransport U y P*(signedTransport U u B*signedTransport U (endSigned u B) S):=congrArg (fun w:SU2=>signedTransport U y P*w) (signedTransport_append U u B S)
    _=signedTransport U y P*(signedTransport U u A*signedTransport U (endSigned u A) S):=by rw [hT,hE]
    _=signedTransport U y P*signedTransport U u (A++S):=congrArg (fun w:SU2=>signedTransport U y P*w) (signedTransport_append U u A S).symm
    _=_:=(signedTransport_append U y P (A++S)).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAxialSlidePathInsert432
