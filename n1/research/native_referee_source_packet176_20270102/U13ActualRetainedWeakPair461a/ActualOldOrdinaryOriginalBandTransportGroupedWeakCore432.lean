import ActualOldOrdinaryOriginalBandPathPrice432
import ActualOldOrdinaryOriginalGroupedEnd432
import ActualOldOrdinaryOriginalDirectMismatch432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
/-! Original incoming P sign transport leaf, actual Vf field and
actual Vcolumn transport on the same lifted path. Relative stored
reads and true local Stokes filling are separate. Both retain the
same literal scalar Fourier/AP path coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalBandTransportGroupedPathWeak432{Read:Type}(steps:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a δ T:ℝ)
    (hδ:0≤δ)(hT:0≤T)(x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:toNativeSite x0=x.1)
    (hRead:∀l∈actualOldOrdinaryOriginalReadList432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 Vcolumn) l)≤δ)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x0) (toNativeSite v)≤3*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup Vcolumn v i j)≤T):
    let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
    ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 Vf) x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)) c e-
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 Vcolumn) x.1 (canonicalRoute p.1)) c e‖≤2*δ*D+36*D^2*T:=by
  let r:=actualOldOrdinaryOriginalBandOrderedRoute432 p
  let q:=canonicalRoute p.1
  let F:=actualOldOrdinaryOriginalTupleField432 Vf
  let C:=actualOldOrdinaryOriginalTupleField432 Vcolumn
  let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
  have hs:SameLift r q:=by
    intro i
    have hh:signedNet r i=signedNet q i:=by
      unfold r q actualOldOrdinaryOriginalBandOrderedRoute432
      rw [actualOrderedLiftNet,canonicalRoute_net]
    unfold signedNet at hh
    omega
  have hr:r.length=actualOrdinaryEllCoverLength432 p.1:=actualOldOrdinaryOriginalBandOrderedLength432 p
  have hq:q.length=r.length:=by unfold q;rw [canonicalRoute_length,hr];rfl
  have ht:r.length+2*q.length=3*actualOrdinaryEllCoverLength432 p.1:=by omega
  have hS:=actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432 Vcolumn x0 (r.length+2*q.length) T hT
    (fun v hv i j=>hBall v (by rwa [ht] at hv) i j)
  have hSt:=actualOldOrdinaryOriginalSameLiftLocalAdjoint432 Vcolumn x0 r q hs (2*T) (by positivity) hS c e
  have hSt':‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N C x.1 r) c e-
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N C x.1 q) c e‖≤36*D^2*T:=by
    rw [←hx,actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
    rw [ht] at hSt
    push_cast at hSt
    exact hSt.trans_eq (by dsimp [D];ring)
  have hRel':‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N F x.1 r) c e-
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N C x.1 r) c e‖≤2*δ*D:=by
    have hh:=actualOldOrdinaryOriginalAdjointTransportWeak432 N F C x.1 r δ hδ hRead c e
    rw [hr] at hh
    exact hh
  have hh:‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N F x.1 r) c e-
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N C x.1 q) c e‖≤2*δ*D+36*D^2*T:=by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (adMatrix (actualOldOrdinaryOriginalPathTransport432 N C x.1 r) c e) _).trans (add_le_add hRel' hSt')
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportGroupedPathWeak432
