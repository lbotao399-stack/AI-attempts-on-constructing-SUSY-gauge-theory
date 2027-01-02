import ActualOldOrdinaryOriginalBandProjectionMass432
/-! True degree≥1 part of the original binomial band correction.
The original degree label k+1 is retained; absolute complete mass
has the true small E factor. No cancellation of intermediate colors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {Read:Type}
namespace ActualCountableColorPath
variable {I:Type}[Fintype I][DecidableEq I]
theorem positiveRowMass_positivePowerSeries432(E:ActualCountableColorPath I I Read)(c:ℕ→ℂ)(hc:∀k,‖c k‖≤1)
    (b:ℝ≥0∞)(hb:b≤(2:ℝ≥0∞)⁻¹)(hE:∀i c,E.positiveRowMass i c≤b)(i:I)(d:Fin 3):
    (ActualCountableColorPath.series (fun k=>c (k+1)) (fun k=>E.pow (k+1))).positiveRowMass i d≤2*b:=by
  calc
    _≤∑'k:ℕ,(E.pow (k+1)).positiveRowMass i d:=positiveRowMass_series_le _ _ (fun k=>hc (k+1)) i d
    _≤∑'k:ℕ,b*((2:ℝ≥0∞)⁻¹)^k:=by
      apply ENNReal.tsum_le_tsum
      intro k
      exact (positiveRowMass_pow_le E b hE (k+1) i d).trans (by rw [pow_succ']; exact mul_le_mul_left' (pow_le_pow_left' hb k) _)
    _=_:=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_comm]
theorem positiveColumnMass_positivePowerSeries432(E:ActualCountableColorPath I I Read)(c:ℕ→ℂ)(hc:∀k,‖c k‖≤1)
    (b:ℝ≥0∞)(hb:b≤(2:ℝ≥0∞)⁻¹)(hE:∀i c,E.positiveColumnMass i c≤b)(i:I)(d:Fin 3):
    (ActualCountableColorPath.series (fun k=>c (k+1)) (fun k=>E.pow (k+1))).positiveColumnMass i d≤2*b:=by
  calc
    _≤∑'k:ℕ,(E.pow (k+1)).positiveColumnMass i d:=positiveColumnMass_series_le _ _ (fun k=>hc (k+1)) i d
    _≤∑'k:ℕ,b*((2:ℝ≥0∞)⁻¹)^k:=by
      apply ENNReal.tsum_le_tsum
      intro k
      exact (positiveColumnMass_pow_le E b hE (k+1) i d).trans (by rw [pow_succ']; exact mul_le_mul_left' (pow_le_pow_left' hb k) _)
    _=_:=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_comm]
end ActualCountableColorPath

def actualOldOrdinaryOriginalBandTailBank432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read:=
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
  (A.mul (ActualCountableColorPath.series (fun k=>actualOldOrdinaryOriginalBandBinomial432 (k+1)) (fun k=>E.pow (k+1)))).scale (1/2)

theorem actualOldOrdinaryOriginalBandTailMass432(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let T:=actualOldOrdinaryOriginalBandTailBank432 N steps U cut η K readF stride a
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(A0*(2*E0))
    T.positiveRowMass x c≤C ∧ T.positiveColumnMass x c≤C:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
  let A0:ℝ≥0∞:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
  let E0:ℝ≥0∞:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
  let T:=ActualCountableColorPath.series (fun k=>actualOldOrdinaryOriginalBandBinomial432 (k+1)) (fun k=>E.pow (k+1))
  have hA0:a*stride≤σ/2:=by nlinarith [show 0≤a*stride by positivity]
  have hA(x c):A.positiveRowMass x c≤A0 ∧ A.positiveColumnMass x c≤A0:=by
    have h:=actualOldOrdinaryOriginalBandTransportMass432 N steps U cut readF stride a B σ ha hB hσ hA0 hF x c
    dsimp only at h
    have hS:=actualOldOrdinaryBandTransportEnvelopeMass432 B σ hB hσ
    have hcap:12*(∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p))≤A0:=by
      dsimp [A0];rw [mul_assoc];exact mul_le_mul_left' hS _
    exact ⟨h.1.trans hcap,h.2.trans hcap⟩
  have hE(x c):E.positiveRowMass x c≤E0 ∧ E.positiveColumnMass x c≤E0:=by
    have h:=actualOldOrdinaryOriginalBandErrorMass432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF x c
    dsimp only at h
    have hS:=actualOldOrdinaryBandErrorEnvelopeMass432 B σ η K hB hσ hη.le hK.le
    have hcap:12*(∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p))=E0:=by
      rw [hS,←mul_assoc] <;> rfl
    exact ⟨h.1.trans_eq hcap,h.2.trans_eq hcap⟩
  have hTr:∀x c,T.positiveRowMass x c≤2*E0:=ActualCountableColorPath.positiveRowMass_positivePowerSeries432 E _ actualOldOrdinaryOriginalBandBinomialAbs432 E0 hSmall (fun x c=>(hE x c).1)
  have hTc:∀x c,T.positiveColumnMass x c≤2*E0:=ActualCountableColorPath.positiveColumnMass_positivePowerSeries432 E _ actualOldOrdinaryOriginalBandBinomialAbs432 E0 hSmall (fun x c=>(hE x c).2)
  constructor
  · change ((A.mul T).scale (1/2:ℂ)).positiveRowMass x c≤_
    rw [ActualCountableColorPath.positiveRowMass_scale]
    apply mul_le_mul_left'
    exact (ActualCountableColorPath.positiveRowMass_mul_le A T x c (2*E0) hTr).trans (mul_le_mul_right' (hA x c).1 _)
  · change ((A.mul T).scale (1/2:ℂ)).positiveColumnMass x c≤_
    rw [ActualCountableColorPath.positiveColumnMass_scale]
    apply mul_le_mul_left'
    exact (ActualCountableColorPath.positiveColumnMass_mul_le A T x c A0 (fun i c=>(hA i c).2)).trans (mul_le_mul_left' (hTc x c) _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_positivePowerSeries432
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_positivePowerSeries432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTailMass432
