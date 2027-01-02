import ActualOldOrdinaryOriginalCorrectorEnvelope432
import ActualOldOrdinaryHistorySignFourier432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
open ActualOldOrdinaryOriginalRatePair432
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem actualOldOrdinaryOriginalUniformStageData432 (J:ℕ):
  ∃σ B ηA Acap:ℝ,0<σ∧0<B∧0<ηA∧0<Acap∧
  (∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀t∈s::tail,t.L%2=1)→∀d:LiftVector,∀i j:Fin 4,
    ‖actualOldOrdinaryHistorySignFourier432 tail d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)) ∧
    ‖actualOldOrdinaryHistorySignFourier432 (s::tail) d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ))) ∧
  (∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀t∈s::tail,t.L%2=1)→
    ∀(N M:ℕ)[NeZero N][NeZero M],N=s.L*M→∀(Read:Type)(U:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ),0≤a→4*a≤ηA/(2*(s.L:ℝ)^3)→
      let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail 0 (actualOldOrdinaryOriginalTupleField432 U) cut readF
      Envelope A U readF a (ENNReal.ofReal (Acap*(s.L:ℝ)^14)) 0):=by
  obtain ⟨σ,B,hσ,hB,hS⟩:=actualOldOrdinaryHistorySignFourierUniform432 J
  obtain ⟨ηA,Acap,hηA,hAcap,hA⟩:=actualOldOrdinaryOriginalCorrectorEnvelope432 J
  exact ⟨σ,B,ηA,Acap,hσ,hB,hηA,hAcap,hS,hA⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalUniformStageData432
