import ActualOldOrdinaryOriginalCompressionEnvelope432
import ActualOldOrdinaryOriginalGroupedProjectionWeakMass432
import ActualOldOrdinaryOriginalShiftedConfig432
/-! Actual original incoming/outgoing projection envelope at
a,2a,4a. Uses the same literal history Fourier and true grouped
weak-coherent reads, with actual sign error half-reserve. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
open ActualOldOrdinaryOriginalRatePair432
variable {Read:Type}

theorem actualOldOrdinaryOriginalBandRawCap432(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)
    (a B σ η K:ℝ)(ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹):
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF stride a)
      (ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*(12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)))):=by
  constructor
  · intro i c;exact (actualOldOrdinaryOriginalBandProjectionMass432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF hSmall i c).1
  · intro j e;exact (actualOldOrdinaryOriginalBandProjectionMass432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF hSmall j e).2

theorem actualOldOrdinaryOriginalIncomingEnvelope432(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ δ T η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hδ:0≤δ)(hT:0≤T)(hη:0<η)(hK:0<K)(hstride:8*a≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hRead:∀(x:Fin 4→ZMod N)(p:ActualOldOrdinaryBandPath432),∀l∈actualOldOrdinaryOriginalReadList432 N x (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 Vcolumn) l)≤δ)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup Vcolumn v i j)≤T):
    let P:=actualOldOrdinaryOriginalIncomingRatePair432 steps (actualOldOrdinaryOriginalTupleField432 Vf) cut η K readF
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*A0)
    let C0:=ENNReal.ofReal (12*B*(2*δ+36*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    Envelope P Vcolumn readF a C (ENNReal.ofReal ‖(1/2:ℂ)‖*(C0+A0*(2*E0))):=by
  have hc(V:((Fin 4→ZMod N)×Fin 4)→SU2)(r:ℝ)(hr:0≤r)(hs:r≤4*a):=actualOldOrdinaryOriginalBandRawCap432 N steps V cut readF 1 r B σ η K hr hB hσ hη hK (by push_cast;linarith) hF hSmall
  refine ⟨hc _ a ha (by linarith),hc _ (2*a) (by positivity) (by linarith),hc _ (2*(2*a)) (by positivity) (by linarith),
    hc _ a ha (by linarith),hc _ (2*a) (by positivity) (by linarith),hc _ (2*(2*a)) (by positivity) (by linarith),?_,?_⟩
  · intro i c;exact (actualOldOrdinaryOriginalGroupedIncomingProjectionWeakMass432 steps Vf Vcolumn cut readF a B σ δ T η K ha hB hσ hδ hT hη hK
      (by push_cast;linarith) hSmall hF hRead (fun x v p _=>hWeak v) i c).1
  · intro j e;exact (actualOldOrdinaryOriginalGroupedIncomingProjectionWeakMass432 steps Vf Vcolumn cut readF a B σ δ T η K ha hB hσ hδ hT hη hK
      (by push_cast;linarith) hSmall hF hRead (fun x v p _=>hWeak v) j e).2

theorem actualOldOrdinaryOriginalOutgoingEnvelope432(N M:ℕ)[NeZero N][NeZero M](L:ℕ)(hL:0<L)(hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(Ustar:Config M)(V:Config N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter L hL hNM v)=1)
    (cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ T η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hT:0≤T)(hη:0<η)(hK:0<K)(hstride:8*a*L≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) v i j)≤T):
    let H:=actualOldOrdinaryOriginalOutgoingRatePair432 L hNM steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut η K readC
    let W:=actualOldOrdinaryOriginalShiftConfig432 (fun _=>(((L-1)/2:ℕ):ZMod N)) (repairedFine L Ustar V g d0 χ)
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*A0)
    let C0:=ENNReal.ofReal (12*B*(4*(L:ℝ)*d0+36*(L:ℝ)^2*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    Envelope H W readF a C (ENNReal.ofReal ‖(1/2:ℂ)‖*(C0+A0*(2*E0))):=by
  have hc(V:((Fin 4→ZMod M)×Fin 4)→SU2)(r:ℝ)(hr:0≤r)(hs:r≤4*a):=actualOldOrdinaryOriginalBandRawCap432 M steps V cut readC L r B σ η K hr hB hσ hη hK
    (by nlinarith [mul_le_mul_of_nonneg_right hs (show 0≤(L:ℝ) by positivity)]) hF hSmall
  refine ⟨hc _ a ha (by linarith),hc _ (2*a) (by positivity) (by linarith),hc _ (2*(2*a)) (by positivity) (by linarith),
    hc _ a ha (by linarith),hc _ (2*a) (by positivity) (by linarith),hc _ (2*(2*a)) (by positivity) (by linarith),?_,?_⟩
  · intro i c
    unfold ActualOldOrdinaryOriginalRatePair432.grouped
    rw [actualOldOrdinaryOriginalShiftConfigTuple432]
    exact (actualOldOrdinaryOriginalGroupedOutgoingProjectionWeakMass432 L hL hNM steps Ustar V g d0 hd χ hχ hRoots cut readC readF a B σ T η K ha hB hσ hT hη hK
      (by nlinarith) hSmall hF (fun x v p _=>hWeak v) i c).1
  · intro j e
    unfold ActualOldOrdinaryOriginalRatePair432.grouped
    rw [actualOldOrdinaryOriginalShiftConfigTuple432]
    exact (actualOldOrdinaryOriginalGroupedOutgoingProjectionWeakMass432 L hL hNM steps Ustar V g d0 hd χ hχ hRoots cut readC readF a B σ T η K ha hB hσ hT hη hK
      (by nlinarith) hSmall hF (fun x v p _=>hWeak v) j e).2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandRawCap432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalIncomingEnvelope432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalOutgoingEnvelope432
