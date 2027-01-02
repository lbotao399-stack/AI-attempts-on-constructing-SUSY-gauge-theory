import ActualOldOrdinaryOriginalPhysicalHalfEnvelope432
import ActualOldOrdinaryOriginalAlignedAdmission432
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

theorem actualOldOrdinaryOriginalAlignedPhysicalHalf432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hL:0<s.L)(hNM:N=s.L*M)
    (V Vstar:Config N)(Ustar:Config M)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)
    (d0 η:ℝ)(hd:0≤d0)(hη:0≤η)(χ:ℝ→ℝ)(hχ:∀x,0≤χ x ∧ χ x≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,F.root (fineCenter s.L hL hNM v)=fineCenter s.L hL hNM v)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)
    (a B σ K ε Acap:ℝ)(z:ℂ)(ha:0<a)(hB:0≤B)(hσ:0<σ)(hK:0<K)(he:0<ε)(he1:ε≤1)
    (hε:η+8*d0≤ε)(hz:‖z‖≤ε)(hstrideF:8*a≤σ/2)(hstrideC:8*a*s.L≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*ε*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hFi:∀d i j,‖actualOldOrdinaryHistorySignFourier432 tail d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hFo:∀d i j,‖actualOldOrdinaryHistorySignFourier432 (s::tail) d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hU:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,∀i j:Fin 4,i≠j→chord (plaquetteGroup Ustar v i j)≤η)
    (hGin0:actualOldOrdinaryPathMassCap432 (Gin a) (ENNReal.ofReal ε))
    (hGin2:actualOldOrdinaryPathMassCap432 (Gin (2*a)) (ENNReal.ofReal ε))
    (hGin4:actualOldOrdinaryPathMassCap432 (Gin (2*(2*a))) (ENNReal.ofReal ε)):
    let g:=actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F
    let c:Fin 4→ZMod N:=fun _=>(((s.L-1)/2:ℕ):ZMod N)
    let W:=actualOldOrdinaryOriginalShiftConfig432 c (repairedFine s.L Ustar V g d0 χ)
    let Vf:=actualOldOrdinaryOriginalShiftConfig432 c (actualOldOrdinaryOriginalAlignedFine432 s.L Ustar V Vstar F d0 χ)
    let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail 0 (actualOldOrdinaryOriginalTupleField432 W) cutF readColumn
    let Sb:=stageColumn s.L (s.J-1) a ε
    let Pb:=stageBand B σ K ε ε ε 2 36
    let Hb:=stageBand B σ K d0 ε ε (4*(s.L:ℝ)) (36*(s.L:ℝ)^2)
    let Ab:=stageCorrector s.L Acap
    let Bb:=stat Pb.raw Pb.group (ENNReal.ofReal ε)
    Envelope A W readColumn a Ab.raw Ab.group →
    (product a ε Sb Pb Bb Hb Ab z 0).group≤(2:ℝ≥0∞)⁻¹ →
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalCompressionResidual432
      (actualOldOrdinaryOriginalCompressionPairedProduct432 s tail (actualOldOrdinaryOriginalTupleField432 Vf)
       (actualOldOrdinaryOriginalTupleField432 W) (actualOldOrdinaryOriginalTupleField432 Ustar)
       cutF cutC ε K a readF readColumn readC (Gin a) z 0)
       s.L (actualOldOrdinaryOriginalTupleField432 W) readColumn a) (2:ℝ≥0∞)⁻¹ :=by
  intro g c W Vf A Sb Pb Hb Ab Bb hA hHalf
  have hAd:=actualOldOrdinaryOriginalAlignedAdmission432 s.L hL hNM Ustar V Vstar F d0 η ε hd hη hε χ hχ hRoots hU
  exact actualOldOrdinaryOriginalPhysicalHalfEnvelope432 s tail hL hNM Vf V Ustar g d0 hd χ hχ hAd.1 cutF cutC
    readF readColumn readC Gin rGin hGin a B σ K ε Acap z ha hB hσ hK he he1 hz hstrideF hstrideC hSmall hFi hFo
    hAd.2.1 hGin0 hGin2 hGin4 (fun x p l hl=>hAd.2.2 l) hA hHalf

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAlignedPhysicalHalf432
