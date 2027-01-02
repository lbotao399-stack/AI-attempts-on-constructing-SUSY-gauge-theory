import ActualOldOrdinaryOriginalShiftedRepair432
import ActualOldOrdinaryOriginalBandPathPrice432
import ActualOldOrdinaryOriginalGroupedEnd432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
/-! Actual outgoing H transport leaf in shifted smooth compression chart.
The genuine coarse Ustar word and compatible Vcolumn fine word use
exact L positive/negative expansion per stored hop, then same-lift
local Stokes to the actual canonical fine lift. No second AP sign. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]

theorem actualOldOrdinaryOriginalFineCoarseLiftLength432(L:ℕ)(p:List Step):
    (actualOldOrdinaryOriginalFineCoarseLift432 L p).length=L*p.length:=by
  induction p with
  | nil=>simp [actualOldOrdinaryOriginalFineCoarseLift432]
  | cons s p ih=>simp [actualOldOrdinaryOriginalFineCoarseLift432,ih,mul_add,add_comm,mul_comm]

theorem actualOldOrdinaryOriginalFineCoarseLiftNet432(L:ℕ)(p:List Step)(i:Fin 4):
    signedNet (actualOldOrdinaryOriginalFineCoarseLift432 L p) i=(L:ℤ)*signedNet p i:=by
  have hrep(s:Step)(k:ℕ):signedNet (List.replicate k s) i=(k:ℤ)*signedNet [s] i:=by
    induction k with
    | zero=>simp [signedNet]
    | succ k ih=>rw [List.replicate_succ,show s::List.replicate k s=[s]++List.replicate k s from rfl,signedNet_append,ih,Nat.cast_add,Nat.cast_one];ring
  induction p with
  | nil=>simp [actualOldOrdinaryOriginalFineCoarseLift432,signedNet]
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalFineCoarseLift432,List.flatMap_cons,signedNet_append]
    change signedNet (List.replicate L s) i + signedNet (actualOldOrdinaryOriginalFineCoarseLift432 L p) i = _
    rw [hrep,ih,show s::p=[s]++p from rfl,signedNet_append]
    ring

theorem actualOldOrdinaryOriginalCoarseBandGroupedPathWeak432{Read:Type}(L:ℕ)(hL:0<L)(hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(Ustar:Config M)(V:Config N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter L hL hNM v)=1)
    (cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a T:ℝ)(hT:0≤T)(x y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site M)(hx:toNativeSite x0=x.1)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite (fineCenter L hL hNM x0)) (toNativeSite v)≤3*L*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) v i j)≤T):
    let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
    let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
    ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 M (actualOldOrdinaryOriginalTupleField432 Ustar) x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)) c e-
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N W (actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) (canonicalRoute (fun i=>(L:ℤ)*p.1 i))) c e‖≤
      4*(L:ℝ)*d0*D+36*((L:ℝ)*D)^2*T:=by
  let r:=actualOldOrdinaryOriginalBandOrderedRoute432 p
  let rr:=actualOldOrdinaryOriginalFineCoarseLift432 L r
  let q:=canonicalRoute (fun i=>(L:ℤ)*p.1 i)
  let C:=repairedFine L Ustar V g d0 χ
  let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N)) (actualOldOrdinaryOriginalTupleField432 C)
  let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
  have hLift:SameLift rr q:=by
    intro i
    have h:signedNet rr i=signedNet q i:=by
      unfold rr q r actualOldOrdinaryOriginalBandOrderedRoute432
      rw [actualOldOrdinaryOriginalFineCoarseLiftNet432,actualOrderedLiftNet,canonicalRoute_net]
    unfold signedNet at h
    omega
  have hrr:rr.length=L*actualOrdinaryEllCoverLength432 p.1:=by
    unfold rr
    rw [actualOldOrdinaryOriginalFineCoarseLiftLength432,actualOldOrdinaryOriginalBandOrderedLength432]
  have hq:q.length=rr.length:=by
    unfold q
    rw [canonicalRoute_length,hrr]
    unfold actualOrdinaryEllCoverLength432
    simp [Int.natAbs_mul,Finset.mul_sum]
  have hlen:rr.length+2*q.length=3*L*actualOrdinaryEllCoverLength432 p.1:=by rw [hq,hrr];ring
  have hSt:=actualOldOrdinaryOriginalSameLiftLocalAdjoint432 C (fineCenter L hL hNM x0) rr q hLift (2*T) (by positivity)
    (actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432 C (fineCenter L hL hNM x0) (rr.length+2*q.length) T hT
      (fun v hv i j=>hBall v (by rwa [hlen] at hv) i j)) c e
  have hS':‖adMatrix (signedTransport C (fineCenter L hL hNM x0) rr) c e-
      adMatrix (signedTransport C (fineCenter L hL hNM x0) q) c e‖≤36*((L:ℝ)*D)^2*T:=by
    rw [hlen] at hSt
    push_cast at hSt
    exact hSt.trans_eq (by dsimp [D];ring)
  have hRel:=actualOldOrdinaryOriginalCompatibleCoarseWord432 L hL hNM Ustar V g d0 hd χ hχ hRoots x0 r
  have hA:=actualAdjointEntryChord (signedTransport C (fineCenter L hL hNM x0) rr) (signedTransport Ustar x0 r) c e
  have hR':‖adMatrix (signedTransport Ustar x0 r) c e-adMatrix (signedTransport C (fineCenter L hL hNM x0) rr) c e‖≤4*(L:ℝ)*d0*D:=by
    rw [norm_sub_rev]
    apply hA.trans
    have hh:=mul_le_mul_of_nonneg_left hRel (by norm_num:0≤(2:ℝ))
    rw [actualOldOrdinaryOriginalBandOrderedLength432] at hh
    exact hh.trans_eq (by dsimp [D];ring)
  have hG:‖adMatrix (actualOldOrdinaryOriginalPathTransport432 M (actualOldOrdinaryOriginalTupleField432 Ustar) x.1 r) c e-
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N W (actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) q) c e‖≤
      4*(L:ℝ)*d0*D+36*((L:ℝ)*D)^2*T:=by
    rw [←hx,actualOldOrdinaryOriginalSmoothRootShift432 L hL hNM x0]
    unfold W
    rw [actualOldOrdinaryOriginalShiftPathTransport432,actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (adMatrix (signedTransport C (fineCenter L hL hNM x0) rr) c e) _).trans (add_le_add hR' hS')
  exact hG
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFineCoarseLiftLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFineCoarseLiftNet432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseBandGroupedPathWeak432
