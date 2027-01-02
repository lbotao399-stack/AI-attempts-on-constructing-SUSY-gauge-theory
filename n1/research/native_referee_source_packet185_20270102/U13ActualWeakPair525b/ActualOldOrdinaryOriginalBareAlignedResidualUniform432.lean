import ActualOldOrdinaryOriginalAlignedPhysicalHalf432
import ActualOldOrdinaryOriginalBareGin432
import ActualOldOrdinaryOriginalUniformStageData432
import ActualOldOrdinaryOriginalStageRateThreshold432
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

theorem actualOldOrdinaryOriginalBareAlignedResidualUniform432
    (s:ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 [s])
    (hm:1≤s.J-1)(ho:s.L%2=1)(K:ℝ)(hK:0<K):
    ∃a ε:ℝ,0<a∧0<ε∧ε≤1∧
      ∀(N M:ℕ)[NeZero N][NeZero M],∀(hNM:N=s.L*M),
      ∀(Read:Type)(V Vstar:Config N)(Ustar:Config M)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)
      (d0 η:ℝ),0≤d0→0≤η→η+8*d0≤ε→
      ∀(χ:ℝ→ℝ),(∀x,0≤χ x∧χ x≤1)→
      (∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,F.root (fineCenter s.L s.hL hNM v)=fineCenter s.L s.hL hNM v)→
      (∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,∀i j:Fin 4,i≠j→chord (plaquetteGroup Ustar v i j)≤η)→
      ∀(cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)
      (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(z:ℂ),‖z‖≤ε→
      let g:=actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F
      let c:Fin 4→ZMod N:=fun _=>(((s.L-1)/2:ℕ):ZMod N)
      let W:=actualOldOrdinaryOriginalShiftConfig432 c (repairedFine s.L Ustar V g d0 χ)
      let Vf:=actualOldOrdinaryOriginalShiftConfig432 c (actualOldOrdinaryOriginalAlignedFine432 s.L Ustar V Vstar F d0 χ)
      actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalCompressionResidual432
        (actualOldOrdinaryOriginalCompressionPairedProduct432 s [] (actualOldOrdinaryOriginalTupleField432 Vf)
        (actualOldOrdinaryOriginalTupleField432 W) (actualOldOrdinaryOriginalTupleField432 Ustar)
        cutF cutC ε K a readF readColumn readC (actualOldOrdinaryOriginalBareGin432 a) z 0)
        s.L (actualOldOrdinaryOriginalTupleField432 W) readColumn a) (2:ℝ≥0∞)⁻¹:=by
  obtain ⟨σ,B,ηA,Acap,hσ,hB,hηA,hAcap,hS,hA⟩:=actualOldOrdinaryOriginalUniformStageData432 s.J
  obtain ⟨a,ε,ha,hstrideF,hstrideC,hrA,he,he1,hSmall,hHalf⟩:=actualStageRateThreshold432 s.L (s.J-1) s.hL B σ ηA K Acap hB.le hσ hηA hK.le
  have hodd:∀t∈[s],t.L%2=1:=by
    intro t ht
    have ht':t=s:=by simpa using ht
    rw [ht']
    exact ho
  have hs:=hS s [] rfl hAd hm hodd
  refine ⟨a,ε,ha,he,he1,?_⟩
  intro N M hN hM hNM Read V Vstar Ustar F d0 η hd hη hε χ hχ hRoots hU cutF cutC readF readColumn readC z hz g c W Vf
  letI:=hN; letI:=hM
  let Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read:=actualOldOrdinaryOriginalBareGin432
  have hEnv:=hA s [] rfl hAd hm hodd N M hNM Read W cutF readColumn a ha.le hrA
  exact actualOldOrdinaryOriginalAlignedPhysicalHalf432 s [] s.hL hNM V Vstar Ustar F d0 η hd hη χ hχ hRoots cutF cutC
    readF readColumn readC Gin (fun a _=>actualOldOrdinaryOriginalBareGinReserve432 a) (fun a=>actualOldOrdinaryOriginalBareGinEndpoint432 a)
    a B σ K ε Acap z ha hB.le hσ hK he he1 hε hz hstrideF hstrideC hSmall (fun d i j=>(hs d i j).1) (fun d i j=>(hs d i j).2)
    hU (actualOldOrdinaryOriginalBareGinMass432 a _) (actualOldOrdinaryOriginalBareGinMass432 (2*a) _) (actualOldOrdinaryOriginalBareGinMass432 (2*(2*a)) _)
    hEnv (hHalf d0 z (by linarith) hz)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBareAlignedResidualUniform432
