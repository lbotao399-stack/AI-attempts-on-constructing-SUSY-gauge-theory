import ActualOldOrdinaryOriginalGroupedBandMass432
import ActualOldOrdinaryOriginalBandTransportGroupedWeakSplit432
import ActualOldOrdinaryOriginalCoarseBandGroupedWeakSplit432
/-! The actual two old physical grouped sign transport leaves. Complete
positive row/column after true local P same-pair reads and H shifted
coarse repair word, no independent numerical entry or row callback.
Global whole-bank claim is conditional on the genuine all-read guard. -/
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

theorem actualOldOrdinaryOriginalGroupedIncomingWeakMass432(steps:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ δ T:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hδ:0≤δ)(hT:0≤T)(hstride:2*a≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hRead:∀(x:Fin 4→ZMod N)(p:ActualOldOrdinaryBandPath432),∀l∈actualOldOrdinaryOriginalReadList432 N x (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 Vcolumn) l)≤δ)
    (hBall:∀(x v:XuGap.ActualFiniteSU2OverlapU01.Site N)(p:ActualOldOrdinaryBandPath432),nativeSupDist (toNativeSite x) (toNativeSite v)≤3*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup Vcolumn v i j)≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut readF 1 a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 N steps (fun _=>1) cut readF 1 a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF a
    let C0:=ENNReal.ofReal (12*B*(2*δ+36*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    R.positiveRowMass x c≤C0 ∧ R.positiveColumnMass x c≤C0:=by
  have hOne(x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut readF 1 a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 N steps (fun _=>1) cut readF 1 a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF a
    ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*(2*δ+36*T)*(1+(actualOrdinaryEllCoverLength432 p.1:ℝ))^2:=by
      let x0:=fromNativeSite x.1
      have hx:toNativeSite x0=x.1:=by funext i;exact fromNativeSiteCoord x.1 i
      have h:=actualOldOrdinaryOriginalBandTransportGroupedWeak432 steps Vf Vcolumn cut readF a δ T hδ hT x y p c e x0 hx (hRead x.1 p)
        (fun v hv i j=>hBall x0 v p hv i j)
      apply h.trans
      rw [mul_assoc (‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
      have hD:0≤D:=by dsimp [D];positivity
      have h1:D≤(1+D)^2:=by nlinarith
      have h2:D^2≤(1+D)^2:=by nlinarith
      change 2*δ*D+36*D^2*T≤(2*δ+36*T)*(1+D)^2
      rw [add_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤2*δ by positivity),mul_le_mul_of_nonneg_left h2 (show 0≤36*T by positivity)]
  exact actualOldOrdinaryOriginalGroupedBandMass432 N N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut readF 1 a B σ (2*δ+36*T)
    ha hB hσ (by positivity) (by simpa using hstride) hF Prod.fst (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF hOne x c

theorem actualOldOrdinaryOriginalGroupedOutgoingWeakMass432(L:ℕ)(hL:0<L)(hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(Ustar:Config M)(V:Config N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter L hL hNM v)=1)
    (cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a B σ T:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hT:0≤T)(hstride:2*a*L≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hBall:∀(x0:XuGap.ActualFiniteSU2OverlapU01.Site M)(v:XuGap.ActualFiniteSU2OverlapU01.Site N)(p:ActualOldOrdinaryBandPath432),
      nativeSupDist (toNativeSite (fineCenter L hL hNM x0)) (toNativeSite v)≤3*L*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) v i j)≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut readC L a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC L a
    let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) W readF a
    let C0:=ENNReal.ofReal (12*B*(4*(L:ℝ)*d0+36*(L:ℝ)^2*T))*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    R.positiveRowMass x c≤C0 ∧ R.positiveColumnMass x c≤C0:=by
  let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
  have hOne(x y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut readC L a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC L a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) W readF a
    ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*(4*(L:ℝ)*d0+36*(L:ℝ)^2*T)*(1+(actualOrdinaryEllCoverLength432 p.1:ℝ))^2:=by
      let x0:=fromNativeSite x.1
      have hx:toNativeSite x0=x.1:=by funext i;exact fromNativeSiteCoord x.1 i
      have h:=actualOldOrdinaryOriginalCoarseBandGroupedWeak432 L hL hNM steps Ustar V g d0 hd χ hχ hRoots cut readC readF a T hT x y p c e x0 hx
        (fun v hv i j=>hBall x0 v p hv i j)
      apply h.trans
      rw [mul_assoc (‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
      have hD:0≤D:=by dsimp [D];positivity
      have h1:D≤(1+D)^2:=by nlinarith
      have h2:D^2≤(1+D)^2:=by nlinarith
      change 4*(L:ℝ)*d0*D+36*((L:ℝ)*D)^2*T≤(4*(L:ℝ)*d0+36*(L:ℝ)^2*T)*(1+D)^2
      rw [add_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤4*(L:ℝ)*d0 by positivity),mul_le_mul_of_nonneg_left h2 (show 0≤36*(L:ℝ)^2*T by positivity)]
  exact actualOldOrdinaryOriginalGroupedBandMass432 N M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut readC L a B σ (4*(L:ℝ)*d0+36*(L:ℝ)^2*T)
    ha hB hσ (by positivity) hstride hF (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) W readF hOne x c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedIncomingWeakMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedOutgoingWeakMass432
