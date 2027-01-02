import ActualOldOrdinaryOriginalColumnPathPrice432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
import ActualOldOrdinaryOriginalGroupedEnd432
/-! Actual variable m-box S direct leaf grouped raw−flat transport
on exactly its own integer lift. True local Stokes filling ball;
no independent numerical coefficient or fitted transport. -/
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

theorem actualOldOrdinaryOriginalVariableColumnGroupedWeak432{Read:Type}(M L m:ℕ)
    (U:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(hT:0≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)
    (p:ActualFirstVariablePathChoice L m)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:toNativeSite x0=x.1)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x0) (toNativeSite v)≤12*m*L+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (actualOldOrdinaryOriginalTupleField432 U) cut readF a
    let Z:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N S Z (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a
    ‖R.coeff x y p c e‖≤‖actualFirstVariableColumnScalar L m‖*(4*((12*m*L:ℕ):ℝ)^2*T):=by
  let r:=actualOldOrdinaryOriginalVariableColumnRoute432 L m p
  let q:=canonicalRoute (actualFirstVariableOffset L m p.1)
  have hs:SameLift r q:=by
    intro i
    have he:signedNet r i=signedNet q i:=by
      change signedNet (actualOldOrdinaryOriginalVariableColumnRoute432 L m p) i=signedNet (canonicalRoute (actualFirstVariableOffset L m p.1)) i
      rw [actualOldOrdinaryOriginalVariableColumnLift432,canonicalRoute_net]
    unfold signedNet at he
    omega
  have hr:r.length≤4*m*L:=actualOldOrdinaryOriginalVariableColumnLength432 L m p
  have hq:q.length=r.length:=by
    unfold r q actualOldOrdinaryOriginalVariableColumnRoute432
    rw [canonicalRoute_length,actualOldNativeOrderedLiftLength432]
  have ht:r.length+2*q.length≤12*m*L:=by rw [show 12*m*L=3*(4*m*L) by ring];omega
  have hS:=actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432 U x0 (r.length+2*q.length) T hT
    (fun v hv i j=>hBall v (hv.trans (by omega)) i j)
  have hSt:=actualOldOrdinaryOriginalSameLiftLocalAdjoint432 U x0 r q hs (2*T) (by positivity) hS c e
  have hSt':‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 U) x.1 r) c e-
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N (actualOldOrdinaryOriginalTupleField432 U) x.1 q) c e‖≤
    4*((12*m*L:ℕ):ℝ)^2*T:=by
    rw [←hx,actualOldOrdinaryOriginalTupleTransport432,actualOldOrdinaryOriginalTupleTransport432]
    have hh:((r.length+2*q.length:ℕ):ℝ)≤((12*m*L:ℕ):ℝ):=by exact_mod_cast ht
    exact hSt.trans (by nlinarith [mul_nonneg hT (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hh 2))])
  unfold actualOldOrdinaryOriginalGroupedEnd432 actualOldOrdinaryOriginalVariableColumnBank432
  dsimp only [Equiv.refl_apply]
  split_ifs with h
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one,Matrix.smul_mul,Matrix.one_mul,←smul_sub]
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,norm_mul,actualOldOrdinaryOriginalPathAPNorm432,mul_one]
    exact mul_le_mul_of_nonneg_left hSt' (norm_nonneg _)
  · simp;positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnGroupedWeak432
