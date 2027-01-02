import ActualOldOrdinaryOriginalBandEnvelopeMass432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Actual original sign and grouped capped error projection bank.
Choosing the actual cap parameter small before L makes the literal
error power series summable in complete positive row/column mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryOriginalBandProjectionMass432{Read:Type}(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let P:=actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF stride a
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*(12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)))
    P.positiveRowMass x c≤C ∧ P.positiveColumnMass x c≤C:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
  let T:=ActualCountableColorPath.series actualOldOrdinaryOriginalBandBinomial432 (ActualCountableColorPath.pow E)
  let C0:ℝ≥0∞:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
  have hA0:a*stride≤σ/2:=by nlinarith [show 0≤a*stride by positivity]
  have hA(x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):A.positiveRowMass x c≤C0 ∧ A.positiveColumnMass x c≤C0:=by
    have h:=actualOldOrdinaryOriginalBandTransportMass432 N steps U cut readF stride a B σ ha hB hσ hA0 hF x c
    dsimp only at h
    have hS:=actualOldOrdinaryBandTransportEnvelopeMass432 B σ hB hσ
    have hcap:12*(∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p))≤C0:=by
      dsimp [C0];rw [mul_assoc];exact mul_le_mul_left' hS _
    exact ⟨h.1.trans hcap,h.2.trans hcap⟩
  have hE(x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):E.positiveRowMass x c≤(2:ℝ≥0∞)⁻¹ ∧ E.positiveColumnMass x c≤(2:ℝ≥0∞)⁻¹:=by
    have h:=actualOldOrdinaryOriginalBandErrorMass432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF x c
    dsimp only at h
    have hS:=actualOldOrdinaryBandErrorEnvelopeMass432 B σ η K hB hσ hη.le hK.le
    have hcap:12*(∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p))≤(2:ℝ≥0∞)⁻¹:=by
      rw [hS,←mul_assoc];exact hSmall
    exact ⟨h.1.trans hcap,h.2.trans hcap⟩
  have hTr:∀x c,T.positiveRowMass x c≤2:=
    ActualCountableColorPath.positiveRowMass_powerSeries_half E _ actualOldOrdinaryOriginalBandBinomialAbs432 (fun x c=>(hE x c).1)
  have hTc:∀x c,T.positiveColumnMass x c≤2:=
    ActualCountableColorPath.positiveColumnMass_powerSeries_half E _ actualOldOrdinaryOriginalBandBinomialAbs432 (fun x c=>(hE x c).2)
  change ((ActualCountableColorPath.one.add (A.mul T)).scale (1/2:ℂ)).positiveRowMass x c≤_ ∧
    ((ActualCountableColorPath.one.add (A.mul T)).scale (1/2:ℂ)).positiveColumnMass x c≤_
  constructor
  · rw [ActualCountableColorPath.positiveRowMass_scale,ActualCountableColorPath.positiveRowMass_add,ActualCountableColorPath.positiveRowMass_one]
    apply mul_le_mul_left'
    apply add_le_add_right
    have h:=ActualCountableColorPath.positiveRowMass_mul_le A T x c 2 hTr
    exact h.trans (by rw [mul_comm 2];exact mul_le_mul_right' (hA x c).1 _)
  · rw [ActualCountableColorPath.positiveColumnMass_scale,ActualCountableColorPath.positiveColumnMass_add,ActualCountableColorPath.positiveColumnMass_one]
    apply mul_le_mul_left'
    apply add_le_add_right
    have h:=ActualCountableColorPath.positiveColumnMass_mul_le A T x c C0 (fun x c=>(hA x c).2)
    exact h.trans (by rw [mul_comm 2];exact mul_le_mul_left' (hTc x c) _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandProjectionMass432
