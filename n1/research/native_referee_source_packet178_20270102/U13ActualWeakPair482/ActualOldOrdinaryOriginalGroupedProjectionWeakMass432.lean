import ActualOldOrdinaryOriginalGroupedProjectionMass432
import ActualOldOrdinaryOriginalBandTransportGroupedWeakSplit432
import ActualOldOrdinaryOriginalCoarseBandGroupedWeakSplit432
/-! Same actual full P and H grouped masses, using the true
physical transport residual and the actual degree≥1 tail. Every
original label retained; physical local weak guards stay explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalGroupedIncomingProjectionWeakMass432(steps:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ δ T η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hδ:0≤δ)(hT:0≤T)(hη:0<η)(hK:0<K)(hstride:2*(2*a)*(1:ℕ)≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hRead:∀(x:Fin 4→ZMod N)(p:ActualOldOrdinaryBandPath432),∀l∈actualOldOrdinaryOriginalReadList432 N x (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 Vcolumn) l)≤δ)
    (hBall:∀(x v:XuGap.ActualFiniteSU2OverlapU01.Site N)(p:ActualOldOrdinaryBandPath432),nativeSupDist (toNativeSite x) (toNativeSite v)≤3*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup Vcolumn v i j)≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandProjectionBank432 N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut η K readF 1 a
    let F:=actualOldOrdinaryOriginalBandProjectionBank432 N steps (fun _=>1) cut η K readF 1 a
    let h:=actualOldOrdinaryOriginalBandProjectionShape432 N steps (actualOldOrdinaryOriginalTupleField432 Vf) (fun _=>1) cut η K readF 1 a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv Prod.fst (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF a
    let C0:=ENNReal.ofReal (12*B*(2*δ+36*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(C0+A0*(2*E0))
    R.positiveRowMass x c≤C ∧ R.positiveColumnMass x c≤C :=by
  have hs:2*a≤σ/2:=by push_cast at hstride;nlinarith
  have hD:=actualOldOrdinaryOriginalGroupedIncomingWeakMass432 steps Vf Vcolumn cut readF a B σ δ T ha hB hσ hδ hT hs hF hRead hBall x c
  exact actualOldOrdinaryOriginalGroupedProjectionMass432 N N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut η K readF 1 a B σ ha hB hσ hη hK hstride hF hSmall
    Prod.fst (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF x c _ hD

theorem actualOldOrdinaryOriginalGroupedOutgoingProjectionWeakMass432(L:ℕ)(hL:0<L)(hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(Ustar:Config M)(V:Config N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter L hL hNM v)=1)
    (cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ T η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hT:0≤T)(hη:0<η)(hK:0<K)(hstride:2*(2*a)*L≤σ/2)
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hBall:∀(x0:XuGap.ActualFiniteSU2OverlapU01.Site M)(v:XuGap.ActualFiniteSU2OverlapU01.Site N)(p:ActualOldOrdinaryBandPath432),
      nativeSupDist (toNativeSite (fineCenter L hL hNM x0)) (toNativeSite v)≤3*L*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) v i j)≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandProjectionBank432 M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut η K readC L a
    let F:=actualOldOrdinaryOriginalBandProjectionBank432 M steps (fun _=>1) cut η K readC L a
    let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
    let h:=actualOldOrdinaryOriginalBandProjectionShape432 M steps (actualOldOrdinaryOriginalTupleField432 Ustar) (fun _=>1) cut η K readC L a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) W readF a
    let C0:=ENNReal.ofReal (12*B*(4*(L:ℝ)*d0+36*(L:ℝ)^2*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(C0+A0*(2*E0))
    R.positiveRowMass x c≤C ∧ R.positiveColumnMass x c≤C :=by
  have hs:2*a*L≤σ/2:=by nlinarith [show 0≤a*(L:ℝ) by positivity]
  have hD:=actualOldOrdinaryOriginalGroupedOutgoingWeakMass432 L hL hNM steps Ustar V g d0 hd χ hχ hRoots cut readC readF a B σ T ha hB hσ hT hs hF hBall x c
  exact actualOldOrdinaryOriginalGroupedProjectionMass432 N M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut η K readC L a B σ ha hB hσ hη hK hstride hF hSmall
    (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1)
    (actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N)) (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))) readF x c _ hD

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedIncomingProjectionWeakMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedOutgoingProjectionWeakMass432
