import ActualOldOrdinaryOriginalStageJointThreshold432
import ActualOldOrdinaryOriginalPhysicalRateRebind432
import ActualOldOrdinaryOriginalColumnEnvelope432
import ActualOldOrdinaryOriginalCorrectorEnvelope432
import ActualOldOrdinaryOriginalBandEnvelope432
import ActualOldOrdinaryOriginalGroupedReadMass432
import ActualOldOrdinaryOriginalPhysicalResidualMass432
import ActualOldOrdinaryOriginalGinEnvelope432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators ENNReal
open ActualOldOrdinaryOriginalRatePair432 ActualOldOrdinaryOriginalBudget432
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalPhysicalHalfEnvelope432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hL:0<s.L)(hNM:N=s.L*M)
    (Vf V:Config N)(Ustar:Config M)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀x,0≤χ x ∧ χ x≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter s.L hL hNM v)=1)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)
    (a B σ K ε Acap:ℝ)(z:ℂ)(ha:0<a)(hB:0≤B)(hσ:0<σ)(hK:0<K)(he:0<ε)(he1:ε≤1)
    (hz:‖z‖≤ε)(hstrideF:8*a≤σ/2)(hstrideC:8*a*s.L≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*ε*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hFi:∀d i j,‖actualOldOrdinaryHistorySignFourier432 tail d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hFo:∀d i j,‖actualOldOrdinaryHistorySignFourier432 (s::tail) d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup (repairedFine s.L Ustar V g d0 χ) v i j)≤ε)
    (hGin0:actualOldOrdinaryPathMassCap432 (Gin a) (ENNReal.ofReal ε))
    (hGin2:actualOldOrdinaryPathMassCap432 (Gin (2*a)) (ENNReal.ofReal ε))
    (hGin4:actualOldOrdinaryPathMassCap432 (Gin (2*(2*a))) (ENNReal.ofReal ε)):
    let W:=actualOldOrdinaryOriginalShiftConfig432 (fun _=>(((s.L-1)/2:ℕ):ZMod N)) (repairedFine s.L Ustar V g d0 χ)
    let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail 0 (actualOldOrdinaryOriginalTupleField432 W) cutF readColumn
    let Sb:=stageColumn s.L (s.J-1) a ε
    let Pb:=stageBand B σ K ε ε ε 2 36
    let Hb:=stageBand B σ K d0 ε ε (4*(s.L:ℝ)) (36*(s.L:ℝ)^2)
    let Ab:=stageCorrector s.L Acap
    let Bb:=stat Pb.raw Pb.group (ENNReal.ofReal ε)
    (∀(x:Fin 4→ZMod N)(p:ActualOldOrdinaryBandPath432),∀l∈actualOldOrdinaryOriginalReadList432 N x (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 W) l)≤ε) →
    Envelope A W readColumn a Ab.raw Ab.group →
    (product a ε Sb Pb Bb Hb Ab z 0).group≤(2:ℝ≥0∞)⁻¹ →
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalCompressionResidual432
      (actualOldOrdinaryOriginalCompressionPairedProduct432 s tail (actualOldOrdinaryOriginalTupleField432 Vf)
       (actualOldOrdinaryOriginalTupleField432 W) (actualOldOrdinaryOriginalTupleField432 Ustar)
       cutF cutC ε K a readF readColumn readC (Gin a) z 0)
       s.L (actualOldOrdinaryOriginalTupleField432 W) readColumn a) (2:ℝ≥0∞)⁻¹ :=by
  intro W A Sb Pb Hb Ab Bb hRead hA hHalf
  have hw : ∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup W v i j)≤ε :=by
    intro v i j;dsimp [W];rw [actualOldOrdinaryOriginalShiftPlaquette432];exact hWeak _ i j
  let S:=actualOldOrdinaryOriginalColumnRatePair432 (N:=N) (M:=M) s.L (s.J-1) (actualOldOrdinaryOriginalTupleField432 W) cutF readColumn
  let P:=actualOldOrdinaryOriginalIncomingRatePair432 tail (actualOldOrdinaryOriginalTupleField432 Vf) cutF ε K readF
  let H:=actualOldOrdinaryOriginalOutgoingRatePair432 s.L hNM (s::tail) (actualOldOrdinaryOriginalTupleField432 Ustar) cutC ε K readC
  let G:=actualOldOrdinaryOriginalGinRatePair432 Gin rGin hGin
  have hS:Envelope S W readColumn a Sb.raw Sb.group:=
    actualOldOrdinaryOriginalColumnEnvelope432 s.L (s.J-1) hL hNM W cutF readColumn a ε ha.le he.le hw
  have hP0:Envelope P W readF a Pb.raw Pb.group:=
    actualOldOrdinaryOriginalIncomingEnvelope432 N tail Vf W cutF readF a B σ ε ε ε K ha.le hB hσ he.le he.le he hK hstrideF hSmall hFi hRead hw
  have hP:=actualOldOrdinaryOriginalEnvelopeReadRebind432 P W readF readColumn a Pb.raw Pb.group hP0
  have hH:Envelope H W readColumn a Hb.raw Hb.group:=
    actualOldOrdinaryOriginalOutgoingEnvelope432 N M s.L hL hNM (s::tail) Ustar V g d0 hd χ hχ hRoots cutC readC readColumn a B σ ε ε K ha.le hB hσ he.le he hK hstrideC hSmall hFo hWeak
  have hBstat:Envelope (actualOldOrdinaryOriginalStationaryRatePair432 P G) W readColumn a Bb.raw Bb.group:=
    actualOldOrdinaryOriginalStationaryEnvelope432 P Gin rGin hGin W readColumn a ha.le (ENNReal.ofReal ε) Pb.raw Pb.group hP hGin0 hGin2 hGin4
  have hEnv:=actualOldOrdinaryOriginalCompressionEnvelope432 s.L S P G H A W readColumn a ε ha he.le hw z 0 (hz.trans he1) Sb Pb Bb Hb Ab hS hP hBstat hH hA
  let C:=actualOldOrdinaryOriginalPhysicalCompressionRatePair432 s tail hNM (actualOldOrdinaryOriginalTupleField432 Vf)
    (actualOldOrdinaryOriginalTupleField432 W) (actualOldOrdinaryOriginalTupleField432 Ustar) cutF cutC ε K readF readColumn readC Gin rGin hGin z 0
  have hcap:actualOldOrdinaryPathMassCap432 (C.grouped W readColumn a) (2:ℝ≥0∞)⁻¹ :=
    ⟨fun x c=>(hEnv.grp.1 x c).trans hHalf,fun x c=>(hEnv.grp.2 x c).trans hHalf⟩
  exact actualOldOrdinaryOriginalPhysicalResidualMass432 s tail hNM (actualOldOrdinaryOriginalTupleField432 Vf) W
    (actualOldOrdinaryOriginalTupleField432 Ustar) cutF cutC ε K readF readColumn readC Gin rGin hGin z 0 a _ hcap
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPhysicalHalfEnvelope432
