import ActualOldOrdinaryOriginalBandProjectionMass432
/-! The actual two signed incoming/outgoing history projection banks
have uniform complete positive mass. The original band cap parameter
is restricted before L, the read map and physical period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryOriginalBandUniformMass432(J:ℕ)(K:ℝ)(hK:0<K):
    ∃σ η0 C:ℝ,0<σ ∧ 0<η0 ∧ 0<C ∧ ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀{Read:Type}(N:ℕ)[NeZero N](U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
        (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a η:ℝ),
      0≤a→2*a*stride≤σ/2→0<η→η≤η0→
      ∀(x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3),
      let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail U cut η K readF stride a
      let H:=actualOldOrdinaryOriginalBandProjectionBank432 N (s::tail) U cut η K readF stride a
      P.positiveRowMass x c≤ENNReal.ofReal C ∧ P.positiveColumnMass x c≤ENNReal.ofReal C ∧
      H.positiveRowMass x c≤ENNReal.ofReal C ∧ H.positiveColumnMass x c≤ENNReal.ofReal C:=by
  obtain ⟨σ,B,hσ,hB,hF⟩:=actualOldOrdinaryHistorySignFourierUniform432 J
  let S:=actualOldOrdinaryBandShellMass432 σ
  have hS:0≤S:=tsum_nonneg (actualOldOrdinaryBandShellNonneg432 σ)
  let η0:ℝ:=(2*(1+96*K*B^2*S^2))⁻¹
  let C:ℝ:=1+24*B*S
  have hη0:0<η0:=by dsimp [η0];positivity
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨σ,η0,C,hσ,hη0,hC,?_⟩
  intro s tail hJ hAd hm ho Read N hN U cut readF stride a η ha hstride hη hηle x c
  letI:=hN
  have hsmallR:96*K*η*B^2*S^2≤1/2:=by
    have ht:0≤96*K*B^2*S^2:=by positivity
    have h:=mul_le_mul_of_nonneg_left hηle ht
    have h1:η0*(2*(1+96*K*B^2*S^2))=1:=by dsimp [η0];field_simp
    have h2:η0*(96*K*B^2*S^2)≤1/2:=by
      nlinarith [show 0≤η0 by positivity]
    calc
      _=(96*K*B^2*S^2)*η:=by ring
      _≤(96*K*B^2*S^2)*η0:=h
      _≤_:=by rw [mul_comm];exact h2
  have hsmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal S)^2≤(2:ℝ≥0∞)⁻¹:=by
    rw [show (12:ℝ≥0∞)=ENNReal.ofReal (12:ℝ) by norm_num,←ENNReal.ofReal_pow hS,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    have he:(2:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/2:ℝ):=by rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hsmallR]
  have hcap:ENNReal.ofReal ‖(1/2:ℂ)‖*(1+2*(12*ENNReal.ofReal B*ENNReal.ofReal S))≤ENNReal.ofReal C:=by
    rw [show ‖(1/2:ℂ)‖=1/2 by norm_num,show (12:ℝ≥0∞)=ENNReal.ofReal (12:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_one,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    nlinarith [mul_nonneg hB.le hS]
  have hp:=actualOldOrdinaryOriginalBandProjectionMass432 N tail U cut readF stride a B σ η K ha hB.le hσ hη hK hstride
    (fun d i j=>(hF s tail hJ hAd hm ho d i j).1) hsmall x c
  have hh:=actualOldOrdinaryOriginalBandProjectionMass432 N (s::tail) U cut readF stride a B σ η K ha hB.le hσ hη hK hstride
    (fun d i j=>(hF s tail hJ hAd hm ho d i j).2) hsmall x c
  exact ⟨hp.1.trans hcap,hp.2.trans hcap,hh.1.trans hcap,hh.2.trans hcap⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandUniformMass432
